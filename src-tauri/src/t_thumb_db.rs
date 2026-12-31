//! Dedicated per-library SQLite thumbnail cache (`{cache_root}/{library_id}/thumbnails/thumbnails.db`).
//!
//! Keeps multi-gigabyte thumbnail BLOBs out of the main catalog `library.db` while
//! replacing tens of thousands of loose filesystem files with a single WAL + mmap
//! database tuned for 15–50 KiB BLOBs (`page_size=16384`, `auto_vacuum=INCREMENTAL`,
//! `synchronous=NORMAL`, batched single-writer commits, concurrent read-only pool,
//! and an in-memory write-behind + hot LRU cache).

use once_cell::sync::Lazy;
use rusqlite::{Connection, ErrorCode, OpenFlags, OptionalExtension, params, params_from_iter};
use serde::Serialize;
use std::collections::{HashMap, HashSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{self, RecvTimeoutError, SyncSender};
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};
use tauri::Emitter;

use crate::{t_cache_storage, t_protocol};

pub(crate) const THUMB_DB_DIR_NAME: &str = "thumbnails";
pub(crate) const THUMB_DB_FILE_NAME: &str = "thumbnails.db";
const META_LEGACY_MIGRATED: &str = "legacy_migrated";
const WRITE_CHANNEL_CAPACITY: usize = 512;
const WRITE_BATCH_MAX_ITEMS: usize = 64;
const WRITE_BATCH_MAX_WAIT: Duration = Duration::from_millis(150);
const READ_POOL_MAX_CONNS: usize = 8;
const RAM_LRU_MAX_BYTES: usize = 48 * 1024 * 1024;
const LEGACY_MIGRATION_BATCH_SIZE: usize = 256;
const LEGACY_EXTENSIONS: [&str; 6] = ["jpg", "png", "gif", "webp", "bmp", "avif"];
const AUTO_RECLAIM_FREELIST_THRESHOLD_PAGES: i64 = 128; // 128 * 16 KiB = 2 MiB
const UNLINK_LOCK_RETRY_DELAYS_MS: [u64; 3] = [15, 40, 100];
const MIGRATION_PROGRESS_EMIT_INTERVAL: Duration = Duration::from_millis(250);

#[derive(Clone, Debug, Serialize)]
pub struct ThumbCacheMigrationProgressPayload {
    pub library_id: String,
    pub done: u64,
    pub total: u64,
    pub active: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct StoredThumb {
    pub file_id: i64,
    pub thumb_key: String,
    pub mime_type: String,
    pub thumb_size: i64,
    pub thumb_mtime: Option<i64>,
    pub updated_at: i64,
    pub data: Arc<Vec<u8>>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct LegacyMigrationStats {
    pub migrated_files: u64,
    pub migrated_bytes: u64,
    pub inline_migrated: u64,
    pub orphans_removed: u64,
    pub deferred_unlinks: u64,
}

#[derive(Default)]
struct RamThumbCache {
    /// Uncommitted writes pinned in RAM so reads right after generation hit immediately.
    pending: HashMap<i64, (u64, StoredThumb)>,
    /// Uncommitted deletes preventing stale DB rows from resurfacing before commit.
    deleted_pending: HashMap<i64, u64>,
    /// Bounded hot LRU cache of recently read/written thumbnails.
    lru: HashMap<i64, StoredThumb>,
    lru_order: VecDeque<i64>,
    lru_bytes: usize,
}

impl RamThumbCache {
    fn get(&mut self, file_id: i64) -> Option<Option<StoredThumb>> {
        if let Some((_, thumb)) = self.pending.get(&file_id) {
            return Some(Some(thumb.clone()));
        }
        if self.deleted_pending.contains_key(&file_id) {
            return Some(None);
        }
        if let Some(thumb) = self.lru.get(&file_id).cloned() {
            self.touch_lru(file_id);
            return Some(Some(thumb));
        }
        None
    }

    fn insert_pending(&mut self, seq: u64, thumb: StoredThumb) {
        let file_id = thumb.file_id;
        self.deleted_pending.remove(&file_id);
        self.pending.insert(file_id, (seq, thumb.clone()));
        self.insert_lru(thumb);
    }

    fn mark_deleted_pending(&mut self, seq: u64, file_ids: &[i64]) {
        for &file_id in file_ids {
            self.pending.remove(&file_id);
            self.deleted_pending.insert(file_id, seq);
            self.remove_lru(file_id);
        }
    }

    fn complete_committed(&mut self, committed_puts: &[(i64, u64)], committed_deletes: &[(i64, u64)]) {
        for &(file_id, seq) in committed_puts {
            if self.pending.get(&file_id).is_some_and(|(cur, _)| *cur <= seq) {
                self.pending.remove(&file_id);
            }
        }
        for &(file_id, seq) in committed_deletes {
            if self.deleted_pending.get(&file_id).is_some_and(|cur| *cur <= seq) {
                self.deleted_pending.remove(&file_id);
            }
        }
    }

    fn insert_lru(&mut self, thumb: StoredThumb) {
        let bytes = thumb.data.len();
        if bytes > RAM_LRU_MAX_BYTES / 4 {
            return;
        }
        let file_id = thumb.file_id;
        if let Some(old) = self.lru.insert(file_id, thumb) {
            self.lru_bytes = self.lru_bytes.saturating_sub(old.data.len());
        } else {
            self.lru_order.push_back(file_id);
        }
        self.lru_bytes += bytes;
        while self.lru_bytes > RAM_LRU_MAX_BYTES {
            let Some(evict_id) = self.lru_order.pop_front() else {
                break;
            };
            if let Some(evicted) = self.lru.remove(&evict_id) {
                self.lru_bytes = self.lru_bytes.saturating_sub(evicted.data.len());
            }
        }
    }

    fn touch_lru(&mut self, file_id: i64) {
        if self.lru_order.back() == Some(&file_id) {
            return;
        }
        if let Some(pos) = self.lru_order.iter().position(|id| *id == file_id) {
            self.lru_order.remove(pos);
            self.lru_order.push_back(file_id);
        }
    }

    fn remove_lru(&mut self, file_id: i64) {
        if let Some(old) = self.lru.remove(&file_id) {
            self.lru_bytes = self.lru_bytes.saturating_sub(old.data.len());
            if let Some(pos) = self.lru_order.iter().position(|id| *id == file_id) {
                self.lru_order.remove(pos);
            }
        }
    }

    fn clear_lru(&mut self) {
        self.lru.clear();
        self.lru_order.clear();
        self.lru_bytes = 0;
    }
}

enum WriteCommand {
    Put {
        seq: u64,
        thumb: StoredThumb,
    },
    PutBatch {
        thumbs: Vec<StoredThumb>,
        ignore_existing: bool,
        reply: SyncSender<Result<u64, String>>,
    },
    DeleteMany {
        seq: u64,
        file_ids: Vec<i64>,
    },
    SetMeta {
        key: String,
        value: String,
        reply: SyncSender<Result<(), String>>,
    },
    CleanOrphans {
        valid_keys: HashMap<i64, String>,
        reply: SyncSender<Result<(u64, u64), String>>,
    },
    Flush(SyncSender<Result<(), String>>),
    Checkpoint(SyncSender<Result<(), String>>),
    Shutdown(SyncSender<()>),
}

struct ReadPool {
    db_path: PathBuf,
    conns: Mutex<Vec<Connection>>,
}

impl ReadPool {
    fn new(db_path: PathBuf) -> Self {
        Self {
            db_path,
            conns: Mutex::new(Vec::with_capacity(READ_POOL_MAX_CONNS)),
        }
    }

    fn checkout(&self) -> Result<Connection, String> {
        if let Some(conn) = self
            .conns
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .pop()
        {
            return Ok(conn);
        }
        open_readonly_connection(&self.db_path)
    }

    fn checkin(&self, conn: Connection) {
        let mut pool = self.conns.lock().unwrap_or_else(|e| e.into_inner());
        if pool.len() < READ_POOL_MAX_CONNS {
            pool.push(conn);
        }
    }

    fn clear(&self) {
        self.conns.lock().unwrap_or_else(|e| e.into_inner()).clear();
    }
}

pub(crate) struct ThumbStore {
    ram: Arc<Mutex<RamThumbCache>>,
    read_pool: ReadPool,
    write_tx: SyncSender<WriteCommand>,
    writer_handle: Mutex<Option<JoinHandle<()>>>,
    next_seq: AtomicU64,
    legacy_migrated: AtomicBool,
    closed: AtomicBool,
}

impl ThumbStore {
    /// Open or create a `ThumbStore` at a specific `thumbnails.db` path.
    /// Automatically self-heals by recreating the cache DB if corruption is detected.
    pub(crate) fn open_at_path(db_path: PathBuf) -> Result<Arc<Self>, String> {
        if let Some(parent) = db_path.parent() {
            fs::create_dir_all(parent).map_err(|e| format!("Failed to create thumbnail cache directory: {e}"))?;
        }
        let writer_conn = open_or_recreate_writer_connection(&db_path)?;
        let migrated = writer_conn
            .query_row(
                "SELECT value FROM thumb_meta WHERE key = ?1",
                params![META_LEGACY_MIGRATED],
                |row| row.get::<_, String>(0),
            )
            .optional()
            .map_err(|e| e.to_string())?
            .as_deref()
            == Some("1");

        let ram = Arc::new(Mutex::new(RamThumbCache::default()));
        let ram_for_writer = Arc::clone(&ram);
        let (write_tx, write_rx) = mpsc::sync_channel::<WriteCommand>(WRITE_CHANNEL_CAPACITY);
        let writer_handle = std::thread::Builder::new()
            .name("lap-thumb-writer".to_string())
            .spawn(move || writer_loop(writer_conn, write_rx, ram_for_writer))
            .map_err(|e| format!("Failed to spawn thumbnail writer thread: {e}"))?;

        Ok(Arc::new(Self {
            ram,
            read_pool: ReadPool::new(db_path),
            write_tx,
            writer_handle: Mutex::new(Some(writer_handle)),
            next_seq: AtomicU64::new(1),
            legacy_migrated: AtomicBool::new(migrated),
            closed: AtomicBool::new(false),
        }))
    }

    pub(crate) fn is_legacy_migrated(&self) -> bool {
        self.legacy_migrated.load(Ordering::Acquire)
    }

    pub(crate) fn mark_legacy_migrated(&self) -> Result<(), String> {
        let (tx, rx) = mpsc::sync_channel(1);
        self.write_tx
            .send(WriteCommand::SetMeta {
                key: META_LEGACY_MIGRATED.to_string(),
                value: "1".to_string(),
                reply: tx,
            })
            .map_err(|_| "Thumbnail writer closed".to_string())?;
        rx.recv()
            .map_err(|_| "Thumbnail writer dropped".to_string())??;
        self.legacy_migrated.store(true, Ordering::Release);
        Ok(())
    }

    /// Non-blocking write: immediately visible in RAM cache and committed asynchronously
    /// in a coalesced WAL transaction (up to 64 thumbs or 150 ms).
    pub(crate) fn put_async(&self, thumb: StoredThumb) -> Result<(), String> {
        if self.closed.load(Ordering::Acquire) {
            return Err("Thumbnail store is closed".to_string());
        }
        let seq = self.next_seq.fetch_add(1, Ordering::Relaxed);
        {
            let mut ram = self.ram.lock().unwrap_or_else(|e| e.into_inner());
            ram.insert_pending(seq, thumb.clone());
        }
        self.write_tx
            .send(WriteCommand::Put { seq, thumb })
            .map_err(|_| "Thumbnail writer closed".to_string())
    }

    /// Synchronous batched commit used by the one-shot legacy migrator so files
    /// are only unlinked after their rows are durably committed to `thumbnails.db`.
    pub(crate) fn put_batch_sync(
        &self,
        thumbs: Vec<StoredThumb>,
        ignore_existing: bool,
    ) -> Result<u64, String> {
        if thumbs.is_empty() {
            return Ok(0);
        }
        let (tx, rx) = mpsc::sync_channel(1);
        self.write_tx
            .send(WriteCommand::PutBatch {
                thumbs,
                ignore_existing,
                reply: tx,
            })
            .map_err(|_| "Thumbnail writer closed".to_string())?;
        rx.recv()
            .map_err(|_| "Thumbnail writer dropped".to_string())?
    }

    /// Enqueue deletion of one or more `file_id`s (immediately hidden in RAM).
    pub(crate) fn delete_many_async(&self, file_ids: Vec<i64>) -> Result<(), String> {
        if file_ids.is_empty() || self.closed.load(Ordering::Acquire) {
            return Ok(());
        }
        let seq = self.next_seq.fetch_add(1, Ordering::Relaxed);
        {
            let mut ram = self.ram.lock().unwrap_or_else(|e| e.into_inner());
            ram.mark_deleted_pending(seq, &file_ids);
        }
        self.write_tx
            .send(WriteCommand::DeleteMany { seq, file_ids })
            .map_err(|_| "Thumbnail writer closed".to_string())
    }

    /// Read a single thumbnail by `file_id` (RAM write-behind / LRU -> read-only WAL+mmap pool).
    pub(crate) fn get(&self, file_id: i64) -> Result<Option<StoredThumb>, String> {
        {
            let mut ram = self.ram.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(hit) = ram.get(file_id) {
                return Ok(hit);
            }
        }
        let conn = self.read_pool.checkout()?;
        let res = (|| -> Result<Option<StoredThumb>, rusqlite::Error> {
            let mut stmt = conn.prepare_cached(
                "SELECT file_id, thumb_key, mime_type, thumb_size, thumb_mtime, updated_at, data
                 FROM thumb_blobs WHERE file_id = ?1",
            )?;
            stmt.query_row(params![file_id], |row| {
                let bytes: Vec<u8> = row.get(6)?;
                Ok(StoredThumb {
                    file_id: row.get(0)?,
                    thumb_key: row.get(1)?,
                    mime_type: row.get(2)?,
                    thumb_size: row.get(3)?,
                    thumb_mtime: row.get(4)?,
                    updated_at: row.get(5)?,
                    data: Arc::new(bytes),
                })
            })
            .optional()
        })();
        match res {
            Ok(Some(thumb)) => {
                self.read_pool.checkin(conn);
                let mut ram = self.ram.lock().unwrap_or_else(|e| e.into_inner());
                // Guard against racing with a delete that landed while reading SQLite.
                if ram.deleted_pending.contains_key(&file_id) {
                    return Ok(None);
                }
                if let Some((_, newer)) = ram.pending.get(&file_id) {
                    return Ok(Some(newer.clone()));
                }
                ram.insert_lru(thumb.clone());
                Ok(Some(thumb))
            }
            Ok(None) => {
                self.read_pool.checkin(conn);
                Ok(None)
            }
            Err(err) => {
                if !is_corruption_error(&err) {
                    self.read_pool.checkin(conn);
                }
                Err(err.to_string())
            }
        }
    }

    /// Batch-read thumbnails for a viewport or worker batch in a single SQLite `IN (...)` query.
    pub(crate) fn get_many(&self, file_ids: &[i64]) -> Result<HashMap<i64, StoredThumb>, String> {
        let mut out = HashMap::with_capacity(file_ids.len());
        if file_ids.is_empty() {
            return Ok(out);
        }
        let mut misses = Vec::new();
        {
            let mut ram = self.ram.lock().unwrap_or_else(|e| e.into_inner());
            for &file_id in file_ids {
                match ram.get(file_id) {
                    Some(Some(thumb)) => {
                        out.insert(file_id, thumb);
                    }
                    Some(None) => {}
                    None => misses.push(file_id),
                }
            }
        }
        if misses.is_empty() {
            return Ok(out);
        }

        let conn = self.read_pool.checkout()?;
        let mut fetched = Vec::with_capacity(misses.len());
        let query_res: Result<(), rusqlite::Error> = (|| {
            for chunk in misses.chunks(500) {
                let placeholders = std::iter::repeat("?")
                    .take(chunk.len())
                    .collect::<Vec<_>>()
                    .join(",");
                let sql = format!(
                    "SELECT file_id, thumb_key, mime_type, thumb_size, thumb_mtime, updated_at, data
                     FROM thumb_blobs WHERE file_id IN ({placeholders})"
                );
                let mut stmt = conn.prepare(&sql)?;
                let rows = stmt.query_map(params_from_iter(chunk.iter()), |row| {
                    let bytes: Vec<u8> = row.get(6)?;
                    Ok(StoredThumb {
                        file_id: row.get(0)?,
                        thumb_key: row.get(1)?,
                        mime_type: row.get(2)?,
                        thumb_size: row.get(3)?,
                        thumb_mtime: row.get(4)?,
                        updated_at: row.get(5)?,
                        data: Arc::new(bytes),
                    })
                })?;
                for row in rows {
                    fetched.push(row?);
                }
            }
            Ok(())
        })();

        match query_res {
            Ok(()) => {
                self.read_pool.checkin(conn);
                let mut ram = self.ram.lock().unwrap_or_else(|e| e.into_inner());
                for thumb in fetched {
                    let fid = thumb.file_id;
                    if ram.deleted_pending.contains_key(&fid) {
                        continue;
                    }
                    if let Some((_, newer)) = ram.pending.get(&fid) {
                        out.insert(fid, newer.clone());
                    } else {
                        ram.insert_lru(thumb.clone());
                        out.insert(fid, thumb);
                    }
                }
                Ok(out)
            }
            Err(err) => {
                if !is_corruption_error(&err) {
                    self.read_pool.checkin(conn);
                }
                Err(err.to_string())
            }
        }
    }

    /// Fast metadata-only existence & key check (never reads BLOB overflow pages).
    pub(crate) fn has_key(&self, file_id: i64, thumb_key: &str) -> Result<bool, String> {
        {
            let ram = self.ram.lock().unwrap_or_else(|e| e.into_inner());
            if let Some((_, thumb)) = ram.pending.get(&file_id) {
                return Ok(thumb.thumb_key == thumb_key);
            }
            if ram.deleted_pending.contains_key(&file_id) {
                return Ok(false);
            }
            if let Some(thumb) = ram.lru.get(&file_id) {
                return Ok(thumb.thumb_key == thumb_key);
            }
        }
        let conn = self.read_pool.checkout()?;
        let res = (|| -> Result<Option<String>, rusqlite::Error> {
            let mut stmt =
                conn.prepare_cached("SELECT thumb_key FROM thumb_blobs WHERE file_id = ?1")?;
            stmt.query_row(params![file_id], |row| row.get(0)).optional()
        })();
        match res {
            Ok(key) => {
                self.read_pool.checkin(conn);
                Ok(key.as_deref() == Some(thumb_key))
            }
            Err(err) => {
                if !is_corruption_error(&err) {
                    self.read_pool.checkin(conn);
                }
                Err(err.to_string())
            }
        }
    }

    /// Batch metadata-only key lookup for Phase 1 rescan staleness checks.
    pub(crate) fn get_keys_many(&self, file_ids: &[i64]) -> Result<HashMap<i64, String>, String> {
        let mut out = HashMap::with_capacity(file_ids.len());
        if file_ids.is_empty() {
            return Ok(out);
        }
        let mut misses = Vec::new();
        {
            let ram = self.ram.lock().unwrap_or_else(|e| e.into_inner());
            for &file_id in file_ids {
                if let Some((_, thumb)) = ram.pending.get(&file_id) {
                    out.insert(file_id, thumb.thumb_key.clone());
                } else if ram.deleted_pending.contains_key(&file_id) {
                    // Explicitly absent
                } else if let Some(thumb) = ram.lru.get(&file_id) {
                    out.insert(file_id, thumb.thumb_key.clone());
                } else {
                    misses.push(file_id);
                }
            }
        }
        if misses.is_empty() {
            return Ok(out);
        }
        let conn = self.read_pool.checkout()?;
        let res: Result<(), rusqlite::Error> = (|| {
            for chunk in misses.chunks(500) {
                let placeholders = std::iter::repeat("?")
                    .take(chunk.len())
                    .collect::<Vec<_>>()
                    .join(",");
                let sql = format!(
                    "SELECT file_id, thumb_key FROM thumb_blobs WHERE file_id IN ({placeholders})"
                );
                let mut stmt = conn.prepare(&sql)?;
                let rows = stmt.query_map(params_from_iter(chunk.iter()), |row| {
                    Ok((row.get::<_, i64>(0)?, row.get::<_, String>(1)?))
                })?;
                for row in rows {
                    let (fid, key) = row?;
                    out.insert(fid, key);
                }
            }
            Ok(())
        })();
        match res {
            Ok(()) => {
                self.read_pool.checkin(conn);
                Ok(out)
            }
            Err(err) => {
                if !is_corruption_error(&err) {
                    self.read_pool.checkin(conn);
                }
                Err(err.to_string())
            }
        }
    }

    /// Delete any rows whose `file_id` is absent from `valid_keys` or whose
    /// `thumb_key` no longer matches, then reclaim freed pages incrementally.
    pub(crate) fn clean_orphans(&self, valid_keys: HashMap<i64, String>) -> Result<(u64, u64), String> {
        let (tx, rx) = mpsc::sync_channel(1);
        self.write_tx
            .send(WriteCommand::CleanOrphans {
                valid_keys,
                reply: tx,
            })
            .map_err(|_| "Thumbnail writer closed".to_string())?;
        let res = rx
            .recv()
            .map_err(|_| "Thumbnail writer dropped".to_string())??;
        self.ram.lock().unwrap_or_else(|e| e.into_inner()).clear_lru();
        Ok(res)
    }

    /// Flush all queued writes to `thumbnails.db`.
    pub(crate) fn flush(&self) -> Result<(), String> {
        if self.closed.load(Ordering::Acquire) {
            return Ok(());
        }
        let (tx, rx) = mpsc::sync_channel(1);
        self.write_tx
            .send(WriteCommand::Flush(tx))
            .map_err(|_| "Thumbnail writer closed".to_string())?;
        rx.recv()
            .map_err(|_| "Thumbnail writer dropped".to_string())?
    }

    /// Flush and truncate the WAL journal so `thumbnails.db` is self-contained on disk.
    pub(crate) fn checkpoint(&self) -> Result<(), String> {
        if self.closed.load(Ordering::Acquire) {
            return Ok(());
        }
        // Clear read pool first so no stale read transaction blocks WAL truncation.
        self.read_pool.clear();
        let (tx, rx) = mpsc::sync_channel(1);
        self.write_tx
            .send(WriteCommand::Checkpoint(tx))
            .map_err(|_| "Thumbnail writer closed".to_string())?;
        rx.recv()
            .map_err(|_| "Thumbnail writer dropped".to_string())?
    }

    /// Flush, checkpoint WAL, and close all SQLite handles (required before moving or deleting files on Windows).
    pub(crate) fn shutdown(&self) {
        if self.closed.swap(true, Ordering::AcqRel) {
            return;
        }
        self.read_pool.clear();
        let (tx, rx) = mpsc::sync_channel(1);
        if self.write_tx.send(WriteCommand::Shutdown(tx)).is_ok() {
            let _ = rx.recv_timeout(Duration::from_secs(10));
        }
        if let Some(handle) = self
            .writer_handle
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take()
        {
            let _ = handle.join();
        }
        self.read_pool.clear();
        self.ram.lock().unwrap_or_else(|e| e.into_inner()).clear_lru();
    }
}

impl Drop for ThumbStore {
    fn drop(&mut self) {
        self.shutdown();
    }
}

fn is_corruption_error(err: &rusqlite::Error) -> bool {
    matches!(
        err.sqlite_error_code(),
        Some(ErrorCode::DatabaseCorrupt | ErrorCode::NotADatabase)
    )
}

fn configure_common_pragmas(conn: &Connection) -> Result<(), rusqlite::Error> {
    conn.execute_batch(
        "PRAGMA synchronous = NORMAL;
         PRAGMA mmap_size = 268435456;
         PRAGMA cache_size = -32768;
         PRAGMA temp_store = MEMORY;
         PRAGMA busy_timeout = 5000;",
    )
}

fn init_writer_schema(conn: &Connection, is_fresh: bool) -> Result<(), rusqlite::Error> {
    if is_fresh {
        conn.execute_batch(
            "PRAGMA page_size = 16384;
             PRAGMA auto_vacuum = INCREMENTAL;",
        )?;
    }
    conn.execute_batch(
        "PRAGMA journal_mode = WAL;
         PRAGMA synchronous = NORMAL;
         PRAGMA mmap_size = 268435456;
         PRAGMA cache_size = -32768;
         PRAGMA temp_store = MEMORY;
         PRAGMA busy_timeout = 5000;
         CREATE TABLE IF NOT EXISTS thumb_meta (
             key   TEXT PRIMARY KEY NOT NULL,
             value TEXT NOT NULL
         );
         CREATE TABLE IF NOT EXISTS thumb_blobs (
             file_id     INTEGER PRIMARY KEY NOT NULL,
             thumb_key   TEXT NOT NULL,
             mime_type   TEXT NOT NULL,
             thumb_size  INTEGER NOT NULL,
             thumb_mtime INTEGER,
             byte_len    INTEGER NOT NULL,
             updated_at  INTEGER NOT NULL,
             data        BLOB NOT NULL
         );",
    )
}

fn remove_db_sidecar_files(db_path: &Path) {
    let _ = fs::remove_file(db_path);
    let mut wal = db_path.as_os_str().to_os_string();
    wal.push("-wal");
    let _ = fs::remove_file(PathBuf::from(wal));
    let mut shm = db_path.as_os_str().to_os_string();
    shm.push("-shm");
    let _ = fs::remove_file(PathBuf::from(shm));
}

fn open_or_recreate_writer_connection(db_path: &Path) -> Result<Connection, String> {
    let is_fresh = fs::metadata(db_path).map(|m| m.len() == 0).unwrap_or(true);
    let try_open = |fresh: bool| -> Result<Connection, rusqlite::Error> {
        let conn = Connection::open(db_path)?;
        init_writer_schema(&conn, fresh)?;
        if !fresh {
            let check: String = conn.query_row("PRAGMA quick_check(1)", [], |r| r.get(0))?;
            if !check.eq_ignore_ascii_case("ok") {
                return Err(rusqlite::Error::SqliteFailure(
                    rusqlite::ffi::Error::new(rusqlite::ffi::SQLITE_CORRUPT),
                    Some(format!("PRAGMA quick_check failed: {check}")),
                ));
            }
        }
        Ok(conn)
    };

    match try_open(is_fresh) {
        Ok(conn) => Ok(conn),
        Err(err) if !is_fresh && is_corruption_error(&err) => {
            eprintln!(
                "[thumb_db] Corrupt thumbnail cache '{}' detected ({err}); recreating empty cache.",
                db_path.display()
            );
            remove_db_sidecar_files(db_path);
            try_open(true).map_err(|e| format!("Failed to recreate thumbnail cache DB: {e}"))
        }
        Err(err) => Err(format!("Failed to open thumbnail cache DB: {err}")),
    }
}

fn open_readonly_connection(db_path: &Path) -> Result<Connection, String> {
    let conn = Connection::open_with_flags(
        db_path,
        OpenFlags::SQLITE_OPEN_READ_ONLY | OpenFlags::SQLITE_OPEN_NO_MUTEX,
    )
    .map_err(|e| format!("Failed to open read-only thumbnail cache DB: {e}"))?;
    configure_common_pragmas(&conn).map_err(|e| e.to_string())?;
    Ok(conn)
}

/// Drain all rows of `PRAGMA incremental_vacuum` — SQLite frees pages across
/// `sqlite3_step` calls, whereas `execute_batch` only steps once per statement.
fn run_incremental_vacuum(conn: &Connection, max_pages: Option<i64>) {
    let sql = match max_pages {
        Some(n) => format!("PRAGMA incremental_vacuum({n})"),
        None => "PRAGMA incremental_vacuum".to_string(),
    };
    if let Ok(mut stmt) = conn.prepare(&sql) {
        if let Ok(mut rows) = stmt.query([]) {
            while let Ok(Some(_)) = rows.next() {}
        }
    }
}

fn run_wal_checkpoint_truncate(conn: &Connection) -> Result<(), String> {
    let mut stmt = conn
        .prepare("PRAGMA wal_checkpoint(TRUNCATE)")
        .map_err(|e| e.to_string())?;
    let mut rows = stmt.query([]).map_err(|e| e.to_string())?;
    while rows.next().map_err(|e| e.to_string())?.is_some() {}
    Ok(())
}

fn writer_loop(
    mut conn: Connection,
    rx: mpsc::Receiver<WriteCommand>,
    ram: Arc<Mutex<RamThumbCache>>,
) {
    let mut pending_puts: Vec<(u64, StoredThumb)> = Vec::with_capacity(WRITE_BATCH_MAX_ITEMS);
    let mut pending_deletes: Vec<(u64, Vec<i64>)> = Vec::new();

    let flush_pending = |conn: &mut Connection,
                         puts: &mut Vec<(u64, StoredThumb)>,
                         deletes: &mut Vec<(u64, Vec<i64>)>|
     -> Result<(), String> {
        if puts.is_empty() && deletes.is_empty() {
            return Ok(());
        }
        // Coalesce multiple updates to the same file_id within the batch.
        let mut latest_put: HashMap<i64, (u64, StoredThumb)> = HashMap::with_capacity(puts.len());
        let mut committed_put_seqs = Vec::with_capacity(puts.len());
        for (seq, thumb) in puts.drain(..) {
            committed_put_seqs.push((thumb.file_id, seq));
            latest_put
                .entry(thumb.file_id)
                .and_modify(|existing| {
                    if seq >= existing.0 {
                        *existing = (seq, thumb.clone());
                    }
                })
                .or_insert((seq, thumb));
        }

        let mut latest_delete: HashMap<i64, u64> = HashMap::new();
        let mut committed_del_seqs = Vec::new();
        for (seq, ids) in deletes.drain(..) {
            for id in ids {
                committed_del_seqs.push((id, seq));
                latest_delete
                    .entry(id)
                    .and_modify(|s| *s = (*s).max(seq))
                    .or_insert(seq);
            }
        }
        // Resolve put-vs-delete ordering per file_id using monotonic sequence numbers.
        latest_put.retain(|fid, (put_seq, _)| {
            latest_delete.get(fid).is_none_or(|del_seq| *put_seq > *del_seq)
        });
        latest_delete.retain(|fid, del_seq| {
            latest_put.get(fid).is_none_or(|(put_seq, _)| *del_seq > *put_seq)
        });

        let tx = conn.transaction().map_err(|e| e.to_string())?;
        if !latest_put.is_empty() {
            let mut stmt = tx
                .prepare_cached(
                    "INSERT OR REPLACE INTO thumb_blobs
                     (file_id, thumb_key, mime_type, thumb_size, thumb_mtime, byte_len, updated_at, data)
                     VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)",
                )
                .map_err(|e| e.to_string())?;
            for (_, (_, thumb)) in &latest_put {
                stmt.execute(params![
                    thumb.file_id,
                    &thumb.thumb_key,
                    &thumb.mime_type,
                    thumb.thumb_size,
                    thumb.thumb_mtime,
                    thumb.data.len() as i64,
                    thumb.updated_at,
                    thumb.data.as_slice(),
                ])
                .map_err(|e| e.to_string())?;
            }
        }
        if !latest_delete.is_empty() {
            let mut stmt = tx
                .prepare_cached("DELETE FROM thumb_blobs WHERE file_id = ?1")
                .map_err(|e| e.to_string())?;
            for (&fid, _) in &latest_delete {
                stmt.execute(params![fid]).map_err(|e| e.to_string())?;
            }
        }
        tx.commit().map_err(|e| e.to_string())?;

        // Automatically reclaim disk space incrementally after bulk deletes so
        // removing albums or large selections shrinks `thumbnails.db` without
        // blocking on a full VACUUM.
        if !latest_delete.is_empty() {
            let freelist_pages: i64 = conn
                .query_row("PRAGMA freelist_count", [], |r| r.get(0))
                .unwrap_or(0);
            if freelist_pages >= AUTO_RECLAIM_FREELIST_THRESHOLD_PAGES {
                run_incremental_vacuum(&conn, Some(freelist_pages.min(512)));
            }
        }

        ram.lock()
            .unwrap_or_else(|e| e.into_inner())
            .complete_committed(&committed_put_seqs, &committed_del_seqs);
        Ok(())
    };

    loop {
        let first = match rx.recv() {
            Ok(cmd) => cmd,
            Err(_) => {
                let _ = flush_pending(&mut conn, &mut pending_puts, &mut pending_deletes);
                let _ = conn.execute_batch("PRAGMA wal_checkpoint(TRUNCATE);");
                break;
            }
        };

        let mut immediate_cmd: Option<WriteCommand> = None;
        match first {
            WriteCommand::Put { seq, thumb } => pending_puts.push((seq, thumb)),
            WriteCommand::DeleteMany { seq, file_ids } => pending_deletes.push((seq, file_ids)),
            other => immediate_cmd = Some(other),
        }

        if immediate_cmd.is_none() {
            let deadline = Instant::now() + WRITE_BATCH_MAX_WAIT;
            while pending_puts.len() + pending_deletes.len() < WRITE_BATCH_MAX_ITEMS {
                let remaining = deadline.saturating_duration_since(Instant::now());
                if remaining.is_zero() {
                    break;
                }
                match rx.recv_timeout(remaining) {
                    Ok(WriteCommand::Put { seq, thumb }) => pending_puts.push((seq, thumb)),
                    Ok(WriteCommand::DeleteMany { seq, file_ids }) => {
                        pending_deletes.push((seq, file_ids))
                    }
                    Ok(other) => {
                        immediate_cmd = Some(other);
                        break;
                    }
                    Err(RecvTimeoutError::Timeout) => break,
                    Err(RecvTimeoutError::Disconnected) => {
                        let _ = flush_pending(&mut conn, &mut pending_puts, &mut pending_deletes);
                        let _ = conn.execute_batch("PRAGMA wal_checkpoint(TRUNCATE);");
                        return;
                    }
                }
            }
        }

        let flush_res = flush_pending(&mut conn, &mut pending_puts, &mut pending_deletes);
        if let Err(ref err) = flush_res {
            eprintln!("[thumb_db] Batched thumbnail write failed: {err}");
        }

        if let Some(cmd) = immediate_cmd {
            match cmd {
                WriteCommand::Put { .. } | WriteCommand::DeleteMany { .. } => unreachable!(),
                WriteCommand::PutBatch {
                    thumbs,
                    ignore_existing,
                    reply,
                } => {
                    let res = (|| -> Result<u64, String> {
                        let tx = conn.transaction().map_err(|e| e.to_string())?;
                        let sql = if ignore_existing {
                            "INSERT OR IGNORE INTO thumb_blobs
                             (file_id, thumb_key, mime_type, thumb_size, thumb_mtime, byte_len, updated_at, data)
                             VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)"
                        } else {
                            "INSERT OR REPLACE INTO thumb_blobs
                             (file_id, thumb_key, mime_type, thumb_size, thumb_mtime, byte_len, updated_at, data)
                             VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)"
                        };
                        let mut stmt = tx.prepare_cached(sql).map_err(|e| e.to_string())?;
                        let mut written = 0u64;
                        for thumb in &thumbs {
                            let n = stmt
                                .execute(params![
                                    thumb.file_id,
                                    &thumb.thumb_key,
                                    &thumb.mime_type,
                                    thumb.thumb_size,
                                    thumb.thumb_mtime,
                                    thumb.data.len() as i64,
                                    thumb.updated_at,
                                    thumb.data.as_slice(),
                                ])
                                .map_err(|e| e.to_string())?;
                            written += n as u64;
                        }
                        drop(stmt);
                        tx.commit().map_err(|e| e.to_string())?;
                        Ok(written)
                    })();
                    let _ = reply.send(res);
                }
                WriteCommand::SetMeta { key, value, reply } => {
                    let res = conn
                        .execute(
                            "INSERT OR REPLACE INTO thumb_meta (key, value) VALUES (?1, ?2)",
                            params![key, value],
                        )
                        .map(|_| ())
                        .map_err(|e| e.to_string());
                    let _ = reply.send(res);
                }
                WriteCommand::CleanOrphans { valid_keys, reply } => {
                    let res = (|| -> Result<(u64, u64), String> {
                        let existing: Vec<(i64, String, u64)> = {
                            let mut stmt = conn
                                .prepare("SELECT file_id, thumb_key, byte_len FROM thumb_blobs")
                                .map_err(|e| e.to_string())?;
                            let rows = stmt
                                .query_map([], |row| {
                                    Ok((
                                        row.get::<_, i64>(0)?,
                                        row.get::<_, String>(1)?,
                                        row.get::<_, i64>(2)?.max(0) as u64,
                                    ))
                                })
                                .map_err(|e| e.to_string())?;
                            rows.collect::<Result<Vec<_>, _>>()
                                .map_err(|e| e.to_string())?
                        };
                        let mut to_delete = Vec::new();
                        let mut bytes_freed = 0u64;
                        for (fid, key, blen) in existing {
                            let keep = valid_keys.get(&fid).is_some_and(|expected| expected == &key);
                            if !keep {
                                to_delete.push(fid);
                                bytes_freed = bytes_freed.saturating_add(blen);
                            }
                        }
                        let removed = to_delete.len() as u64;
                        if !to_delete.is_empty() {
                            let tx = conn.transaction().map_err(|e| e.to_string())?;
                            {
                                let mut stmt = tx
                                    .prepare_cached("DELETE FROM thumb_blobs WHERE file_id = ?1")
                                    .map_err(|e| e.to_string())?;
                                for fid in &to_delete {
                                    stmt.execute(params![fid]).map_err(|e| e.to_string())?;
                                }
                            }
                            tx.commit().map_err(|e| e.to_string())?;
                            run_incremental_vacuum(&conn, None);
                            let _ = run_wal_checkpoint_truncate(&conn);
                        }
                        Ok((removed, bytes_freed))
                    })();
                    let _ = reply.send(res);
                }
                WriteCommand::Flush(reply) => {
                    let _ = reply.send(flush_res);
                }
                WriteCommand::Checkpoint(reply) => {
                    let res = flush_res.and_then(|()| run_wal_checkpoint_truncate(&conn));
                    let _ = reply.send(res);
                }
                WriteCommand::Shutdown(reply) => {
                    let _ = run_wal_checkpoint_truncate(&conn);
                    drop(conn);
                    let _ = reply.send(());
                    return;
                }
            }
        }
    }
}

/// Global per-library `ThumbStore` registry.
static THUMB_STORES: Lazy<Mutex<HashMap<(PathBuf, String), Arc<ThumbStore>>>> =
    Lazy::new(|| Mutex::new(HashMap::new()));

/// Libraries currently executing the one-shot legacy loose-file migration.
static ACTIVE_LEGACY_MIGRATIONS: Lazy<Mutex<HashSet<String>>> =
    Lazy::new(|| Mutex::new(HashSet::new()));

/// Latest progress snapshot per library so the frontend can sync on mount or library switch.
static ACTIVE_MIGRATION_PROGRESS: Lazy<Mutex<HashMap<String, ThumbCacheMigrationProgressPayload>>> =
    Lazy::new(|| Mutex::new(HashMap::new()));

pub(crate) fn get_legacy_migration_progress(
    library_id: &str,
) -> Option<ThumbCacheMigrationProgressPayload> {
    ACTIVE_MIGRATION_PROGRESS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(library_id)
        .cloned()
}

fn publish_migration_progress(
    app_handle: Option<&tauri::AppHandle>,
    payload: ThumbCacheMigrationProgressPayload,
) {
    {
        let mut map = ACTIVE_MIGRATION_PROGRESS
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if payload.active {
            map.insert(payload.library_id.clone(), payload.clone());
        } else {
            map.remove(&payload.library_id);
        }
    }
    if let Some(app) = app_handle {
        let _ = app.emit("thumbnail_cache_migration_progress", &payload);
    }
}

fn is_transient_unlink_lock_error(err: &std::io::Error) -> bool {
    if err.kind() == std::io::ErrorKind::PermissionDenied {
        return true;
    }
    #[cfg(windows)]
    if matches!(err.raw_os_error(), Some(5 | 32 | 33)) {
        return true;
    }
    #[cfg(unix)]
    if matches!(err.raw_os_error(), Some(16)) {
        return true;
    }
    false
}

/// Remove a migrated legacy file, retrying briefly on transient OS file locks
/// (such as Windows Defender or desktop indexers). Returns `Ok(true)` if removed
/// or already absent, `Ok(false)` if still locked after retries.
fn remove_file_with_lock_retry(path: &Path) -> Result<bool, std::io::Error> {
    for (attempt, delay_ms) in std::iter::once(0u64)
        .chain(UNLINK_LOCK_RETRY_DELAYS_MS.iter().copied())
        .enumerate()
    {
        if attempt > 0 {
            std::thread::sleep(Duration::from_millis(delay_ms));
        }
        match fs::remove_file(path) {
            Ok(()) => return Ok(true),
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(true),
            Err(err) if is_transient_unlink_lock_error(&err) => continue,
            Err(err) => return Err(err),
        }
    }
    Ok(false)
}

fn remove_dir_with_lock_retry(path: &Path) {
    for (attempt, delay_ms) in [0u64, 25u64].into_iter().enumerate() {
        if attempt > 0 {
            std::thread::sleep(Duration::from_millis(delay_ms));
        }
        match fs::remove_dir(path) {
            Ok(()) => return,
            Err(err) if is_transient_unlink_lock_error(&err) => continue,
            Err(_) => return,
        }
    }
}

#[cfg(windows)]
fn normalize_sqlite_path(path: PathBuf) -> PathBuf {
    let raw = path.to_string_lossy();
    if let Some(rest) = raw.strip_prefix(r"\\?\UNC\") {
        let converted = format!(r"\\{rest}");
        if converted.len() < 248 {
            return PathBuf::from(converted);
        }
    } else if let Some(rest) = raw.strip_prefix(r"\\?\") {
        if rest.len() < 248 {
            return PathBuf::from(rest);
        }
    }
    path
}

#[cfg(not(windows))]
fn normalize_sqlite_path(path: PathBuf) -> PathBuf {
    path
}

pub(crate) fn thumb_db_path_for_root(cache_root: &Path, library_id: &str) -> PathBuf {
    normalize_sqlite_path(
        cache_root
            .join(library_id)
            .join(THUMB_DB_DIR_NAME)
            .join(THUMB_DB_FILE_NAME),
    )
}

pub(crate) fn db_files_disk_size(db_path: &Path) -> u64 {
    let mut total = fs::metadata(db_path).map(|m| m.len()).unwrap_or(0);
    for suffix in ["-wal", "-shm"] {
        let mut p = db_path.as_os_str().to_os_string();
        p.push(suffix);
        total = total.saturating_add(fs::metadata(PathBuf::from(p)).map(|m| m.len()).unwrap_or(0));
    }
    total
}

/// Open (or fetch cached) `ThumbStore` for `library_id` under the current cache root.
pub(crate) fn store_for_library(library_id: &str) -> Result<Arc<ThumbStore>, String> {
    let _access = t_cache_storage::access()?;
    let cache_root = t_cache_storage::root()?;
    let key = (cache_root.clone(), library_id.to_string());
    {
        let stores = THUMB_STORES.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(existing) = stores.get(&key) {
            return Ok(Arc::clone(existing));
        }
    }
    let db_path = thumb_db_path_for_root(&cache_root, library_id);
    let opened = ThumbStore::open_at_path(db_path)?;
    let mut stores = THUMB_STORES.lock().unwrap_or_else(|e| e.into_inner());
    let entry = stores.entry(key).or_insert_with(|| Arc::clone(&opened));
    if !Arc::ptr_eq(entry, &opened) {
        let existing = Arc::clone(entry);
        drop(stores);
        opened.shutdown();
        return Ok(existing);
    }
    Ok(opened)
}

/// Flush all queued thumbnail writes for `library_id` (if open).
pub(crate) fn flush_library(library_id: &str) {
    let matching: Vec<Arc<ThumbStore>> = {
        let stores = THUMB_STORES.lock().unwrap_or_else(|e| e.into_inner());
        stores
            .iter()
            .filter(|((_, lib), _)| lib == library_id)
            .map(|(_, store)| Arc::clone(store))
            .collect()
    };
    for store in matching {
        let _ = store.flush();
    }
}

/// Close and remove all cached `ThumbStore` handles for `library_id`.
pub(crate) fn close_library(library_id: &str) {
    let removed: Vec<Arc<ThumbStore>> = {
        let mut stores = THUMB_STORES.lock().unwrap_or_else(|e| e.into_inner());
        let keys: Vec<_> = stores
            .keys()
            .filter(|(_, lib)| lib == library_id)
            .cloned()
            .collect();
        keys.into_iter()
            .filter_map(|k| stores.remove(&k))
            .collect()
    };
    for store in removed {
        store.shutdown();
    }
}

/// Flush, WAL-checkpoint, and close every open `ThumbStore` (used before cache relocation or app exit).
pub(crate) fn close_all() {
    let all: Vec<Arc<ThumbStore>> = {
        let mut stores = THUMB_STORES.lock().unwrap_or_else(|e| e.into_inner());
        stores.drain().map(|(_, store)| store).collect()
    };
    for store in all {
        store.shutdown();
    }
}

pub(crate) fn has_active_legacy_migrations() -> bool {
    !ACTIVE_LEGACY_MIGRATIONS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .is_empty()
}

/// Spawn a non-blocking one-shot legacy cache migration for `library_id` if
/// `thumbnails.db` has not yet recorded `legacy_migrated = '1'`.
pub(crate) fn trigger_legacy_migration_if_needed(
    app_handle: Option<tauri::AppHandle>,
    library_id: &str,
) {
    let Ok(store) = store_for_library(library_id) else {
        return;
    };
    if store.is_legacy_migrated() {
        return;
    }
    let lib_id = library_id.to_string();
    {
        let mut active = ACTIVE_LEGACY_MIGRATIONS
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if !active.insert(lib_id.clone()) {
            return;
        }
    }
    let _ = std::thread::Builder::new()
        .name(format!("lap-thumb-migrate-{lib_id}"))
        .spawn(move || {
            crate::t_utils::set_background_thread_qos();
            let started = Instant::now();
            let mut last_emit = Instant::now() - MIGRATION_PROGRESS_EMIT_INTERVAL;
            let mut emitted_active = false;
            let mut last_total = 0u64;
            let res = migrate_legacy_cache_for_library_with_progress(
                &lib_id,
                &store,
                |done, total| {
                    if total == 0 {
                        return;
                    }
                    last_total = total;
                    if !emitted_active
                        || done >= total
                        || last_emit.elapsed() >= MIGRATION_PROGRESS_EMIT_INTERVAL
                    {
                        emitted_active = true;
                        last_emit = Instant::now();
                        publish_migration_progress(
                            app_handle.as_ref(),
                            ThumbCacheMigrationProgressPayload {
                                library_id: lib_id.clone(),
                                done: done.min(total),
                                total,
                                active: true,
                            },
                        );
                    }
                },
            );
            if emitted_active {
                publish_migration_progress(
                    app_handle.as_ref(),
                    ThumbCacheMigrationProgressPayload {
                        library_id: lib_id.clone(),
                        done: last_total,
                        total: last_total,
                        active: false,
                    },
                );
            }
            match res {
                Ok(stats) => {
                    if stats.migrated_files > 0
                        || stats.inline_migrated > 0
                        || stats.orphans_removed > 0
                        || stats.deferred_unlinks > 0
                    {
                        let msg = format!(
                            "Migrated thumbnail cache for library '{}' in {:.2}s: {} loose files ({:.1} MiB), {} inline blobs, {} orphans removed, {} deferred unlinks",
                            lib_id,
                            started.elapsed().as_secs_f64(),
                            stats.migrated_files,
                            stats.migrated_bytes as f64 / (1024.0 * 1024.0),
                            stats.inline_migrated,
                            stats.orphans_removed,
                            stats.deferred_unlinks
                        );
                        crate::t_log::info("thumb_db", &msg);
                        eprintln!("[thumb_db] {msg}");
                    }
                }
                Err(err) => {
                    let msg = format!("Legacy thumbnail migration for '{lib_id}' deferred: {err}");
                    crate::t_log::error("thumb_db", &msg);
                    eprintln!("[thumb_db] {msg}");
                }
            }
            ACTIVE_LEGACY_MIGRATIONS
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .remove(&lib_id);
        });
}

fn is_two_hex_dir_name(name: &str) -> bool {
    name.len() == 2 && name.bytes().all(|b| b.is_ascii_hexdigit())
}

/// One-shot, crash-safe, resumable migration of a library's legacy loose thumbnail
/// files (`{cache_root}/{library_id}/{album_id}/{00..ff}/{key}.{ext}`) AND any old
/// inline `athumbs.thumb_data` BLOBs into `thumbnails.db`.
fn migrate_legacy_cache_for_library_with_progress<F>(
    library_id: &str,
    store: &ThumbStore,
    on_progress: F,
) -> Result<LegacyMigrationStats, String>
where
    F: FnMut(u64, u64),
{
    let _access = t_cache_storage::access()?;
    let cache_root = t_cache_storage::root()?;
    let library_cache_dir = cache_root.join(library_id);
    let _lease = crate::t_storage::DbConnectionLease::acquire()?;
    let db_path = crate::t_storage::get_library_db_path(library_id)?;
    if !Path::new(&db_path).is_file() {
        return Ok(LegacyMigrationStats::default());
    }
    let lib_conn = Connection::open(&db_path)
        .map_err(|e| format!("Failed to open library DB for thumbnail migration: {e}"))?;
    let _ = lib_conn.busy_timeout(Duration::from_secs(5));
    migrate_legacy_cache_with_conn_progress(&library_cache_dir, &lib_conn, store, on_progress)
}

/// Core testable migration engine decoupled from global config/library paths.
#[cfg(test)]
pub(crate) fn migrate_legacy_cache_with_conn(
    library_cache_dir: &Path,
    lib_conn: &Connection,
    store: &ThumbStore,
) -> Result<LegacyMigrationStats, String> {
    migrate_legacy_cache_with_conn_progress(library_cache_dir, lib_conn, store, |_, _| {})
}

pub(crate) fn migrate_legacy_cache_with_conn_progress<F>(
    library_cache_dir: &Path,
    lib_conn: &Connection,
    store: &ThumbStore,
    mut on_progress: F,
) -> Result<LegacyMigrationStats, String>
where
    F: FnMut(u64, u64),
{
    if store.is_legacy_migrated() {
        return Ok(LegacyMigrationStats::default());
    }

    let mut stats = LegacyMigrationStats::default();
    let now_ts = chrono::Utc::now().timestamp();

    // 1. Inspect legacy catalog state and discover loose files up front so we
    //    can report an accurate `(done, total)` progress indicator.
    let has_athumbs = lib_conn
        .query_row(
            "SELECT EXISTS(SELECT 1 FROM sqlite_schema WHERE type='table' AND name='athumbs')",
            [],
            |row| row.get::<_, bool>(0),
        )
        .unwrap_or(false);

    let inline_total: u64 = if has_athumbs {
        lib_conn
            .query_row(
                "SELECT COUNT(*) FROM athumbs WHERE thumb_data IS NOT NULL AND length(thumb_data) > 0",
                [],
                |row| row.get::<_, i64>(0),
            )
            .unwrap_or(0)
            .max(0) as u64
    } else {
        0
    };

    let mut key_map: HashMap<String, (i64, Option<i64>, Option<i64>, Option<i64>)> = HashMap::new();
    if has_athumbs {
        // Load referenced thumb_key -> (file_id, thumb_mtime, thumb_size, updated_at) map.
        let mut stmt = lib_conn
            .prepare(
                "SELECT file_id, thumb_key, thumb_mtime, thumb_size, updated_at
                 FROM athumbs
                 WHERE error_code = 0 AND thumb_key IS NOT NULL",
            )
            .map_err(|e| e.to_string())?;
        let rows = stmt
            .query_map([], |row| {
                Ok((
                    row.get::<_, i64>(0)?,
                    row.get::<_, String>(1)?,
                    row.get::<_, Option<i64>>(2)?,
                    row.get::<_, Option<i64>>(3)?,
                    row.get::<_, Option<i64>>(4)?,
                ))
            })
            .map_err(|e| e.to_string())?;
        for row in rows {
            let (file_id, thumb_key, thumb_mtime, thumb_size, updated_at) =
                row.map_err(|e| e.to_string())?;
            key_map.insert(thumb_key, (file_id, thumb_mtime, thumb_size, updated_at));
        }
    }

    // 2. Discover numeric legacy album directories under `{library_cache_dir}/`.
    let mut legacy_album_dirs = Vec::new();
    if library_cache_dir.is_dir() {
        for entry in fs::read_dir(library_cache_dir).map_err(|e| e.to_string())? {
            let entry = entry.map_err(|e| e.to_string())?;
            let name = entry.file_name();
            let Some(name_str) = name.to_str() else {
                continue;
            };
            if name_str.parse::<i64>().is_ok()
                && entry
                    .file_type()
                    .map(|ft| ft.is_dir() && !ft.is_symlink())
                    .unwrap_or(false)
            {
                legacy_album_dirs.push(entry.path());
            }
        }
    }

    // 3. Collect legacy loose thumbnail files strictly inside 2-hex-char bucket dirs
    //    (leaving `{album_id}/edit-thumbnails/` completely untouched!).
    let mut referenced_files: Vec<(PathBuf, i64, String, Option<i64>, i64, i64)> = Vec::new();
    let mut orphan_files: Vec<PathBuf> = Vec::new();
    let mut hex_dirs: Vec<PathBuf> = Vec::new();

    for album_dir in &legacy_album_dirs {
        let Ok(entries) = fs::read_dir(album_dir) else {
            continue;
        };
        for bucket in entries.flatten() {
            let bname = bucket.file_name();
            let Some(bname_str) = bname.to_str() else {
                continue;
            };
            if !is_two_hex_dir_name(bname_str) {
                continue;
            }
            if !bucket
                .file_type()
                .map(|ft| ft.is_dir() && !ft.is_symlink())
                .unwrap_or(false)
            {
                continue;
            }
            let bucket_path = bucket.path();
            hex_dirs.push(bucket_path.clone());
            let Ok(files) = fs::read_dir(&bucket_path) else {
                continue;
            };
            for file_entry in files.flatten() {
                if !file_entry
                    .file_type()
                    .map(|ft| ft.is_file())
                    .unwrap_or(false)
                {
                    continue;
                }
                let path = file_entry.path();
                let ext = path
                    .extension()
                    .and_then(|e| e.to_str())
                    .map(|e| e.to_ascii_lowercase());
                if !ext
                    .as_deref()
                    .is_some_and(|e| LEGACY_EXTENSIONS.contains(&e))
                {
                    continue;
                }
                let Some(stem) = path.file_stem().and_then(|s| s.to_str()) else {
                    continue;
                };
                if let Some(&(file_id, thumb_mtime, thumb_size, updated_at)) = key_map.get(stem) {
                    let key = stem.to_string();
                    referenced_files.push((
                        path,
                        file_id,
                        key,
                        thumb_mtime,
                        thumb_size.unwrap_or(512),
                        updated_at.unwrap_or(now_ts),
                    ));
                } else {
                    orphan_files.push(path);
                }
            }
        }
    }

    let total_work = inline_total + referenced_files.len() as u64 + orphan_files.len() as u64;
    let mut progress_done = 0u64;
    if total_work > 0 {
        on_progress(0, total_work);
    }

    // 4. Offload any very old inline `athumbs.thumb_data` BLOBs from `library.db`
    //    into `thumbnails.db` in 256-row batches, clearing inline BLOBs only after commit.
    if inline_total > 0 {
        loop {
            let batch_rows: Vec<(i64, Option<String>, Option<i64>, Option<i64>, Option<i64>, Vec<u8>)> = {
                let mut stmt = lib_conn
                    .prepare(
                        "SELECT file_id, thumb_key, thumb_mtime, thumb_size, updated_at, thumb_data
                         FROM athumbs
                         WHERE thumb_data IS NOT NULL AND length(thumb_data) > 0
                         LIMIT ?1",
                    )
                    .map_err(|e| e.to_string())?;
                let rows = stmt
                    .query_map(params![LEGACY_MIGRATION_BATCH_SIZE as i64], |row| {
                        Ok((
                            row.get(0)?,
                            row.get(1)?,
                            row.get(2)?,
                            row.get(3)?,
                            row.get(4)?,
                            row.get(5)?,
                        ))
                    })
                    .map_err(|e| e.to_string())?;
                rows.collect::<Result<Vec<_>, _>>()
                    .map_err(|e| e.to_string())?
            };
            if batch_rows.is_empty() {
                break;
            }
            let mut to_store = Vec::with_capacity(batch_rows.len());
            let mut clear_ids = Vec::with_capacity(batch_rows.len());
            for (file_id, thumb_key, thumb_mtime, thumb_size, updated_at, data) in batch_rows {
                clear_ids.push(file_id);
                let mime = t_protocol::detect_image_mime(&data).to_string();
                let key = thumb_key.unwrap_or_else(|| format!("inline-{file_id}"));
                stats.migrated_bytes = stats.migrated_bytes.saturating_add(data.len() as u64);
                to_store.push(StoredThumb {
                    file_id,
                    thumb_key: key,
                    mime_type: mime,
                    thumb_size: thumb_size.unwrap_or(512),
                    thumb_mtime,
                    updated_at: updated_at.unwrap_or(now_ts),
                    data: Arc::new(data),
                });
            }
            store.put_batch_sync(to_store, true)?;
            stats.inline_migrated += clear_ids.len() as u64;
            let tx = lib_conn.unchecked_transaction().map_err(|e| e.to_string())?;
            {
                let mut stmt = tx
                    .prepare_cached("UPDATE athumbs SET thumb_data = NULL WHERE file_id = ?1")
                    .map_err(|e| e.to_string())?;
                for fid in &clear_ids {
                    stmt.execute(params![fid]).map_err(|e| e.to_string())?;
                }
            }
            tx.commit().map_err(|e| e.to_string())?;
            progress_done += clear_ids.len() as u64;
            on_progress(progress_done, total_work);
        }
    }

    // 5. Parallel read + single-tx batched SQLite commit + lock-tolerant commit-then-unlink.
    let worker_count = std::thread::available_parallelism()
        .map(|n| n.get().clamp(2, 4))
        .unwrap_or(2);
    for chunk in referenced_files.chunks(LEGACY_MIGRATION_BATCH_SIZE) {
        let read_results: Vec<Option<(PathBuf, StoredThumb)>> = std::thread::scope(|scope| {
            let sub_size = chunk.len().div_ceil(worker_count).max(1);
            let mut handles = Vec::new();
            for sub in chunk.chunks(sub_size) {
                handles.push(scope.spawn(move || {
                    let mut local = Vec::with_capacity(sub.len());
                    for (path, file_id, key, thumb_mtime, thumb_size, updated_at) in sub {
                        let Ok(data) = fs::read(path) else {
                            local.push(None);
                            continue;
                        };
                        if data.is_empty() {
                            local.push(None);
                            continue;
                        }
                        let mime = t_protocol::detect_image_mime(&data);
                        if !mime.starts_with("image/") {
                            local.push(None);
                            continue;
                        }
                        local.push(Some((
                            path.clone(),
                            StoredThumb {
                                file_id: *file_id,
                                thumb_key: key.clone(),
                                mime_type: mime.to_string(),
                                thumb_size: *thumb_size,
                                thumb_mtime: *thumb_mtime,
                                updated_at: *updated_at,
                                data: Arc::new(data),
                            },
                        )));
                    }
                    local
                }));
            }
            let mut combined = Vec::with_capacity(chunk.len());
            for h in handles {
                if let Ok(part) = h.join() {
                    combined.extend(part);
                }
            }
            combined
        });

        let mut thumbs = Vec::with_capacity(read_results.len());
        let mut paths_to_unlink = Vec::with_capacity(read_results.len());
        let mut batch_bytes = 0u64;
        for item in read_results.into_iter().flatten() {
            batch_bytes = batch_bytes.saturating_add(item.1.data.len() as u64);
            paths_to_unlink.push(item.0);
            thumbs.push(item.1);
        }
        if !thumbs.is_empty() {
            store.put_batch_sync(thumbs, true)?;
            stats.migrated_files += paths_to_unlink.len() as u64;
            stats.migrated_bytes = stats.migrated_bytes.saturating_add(batch_bytes);
            // Commit succeeded: remove the migrated legacy files with lock retry.
            // If an external process (e.g. AV scanner on Windows) holds a persistent
            // lock, defer marking `legacy_migrated` so the next launch finishes cleanup
            // with `INSERT OR IGNORE` and zero duplicate data loss.
            for path in paths_to_unlink {
                match remove_file_with_lock_retry(&path) {
                    Ok(true) => {}
                    Ok(false) | Err(_) => {
                        stats.deferred_unlinks += 1;
                    }
                }
            }
        }
        progress_done += chunk.len() as u64;
        on_progress(progress_done, total_work);
    }

    // 6. Remove unreferenced legacy orphan files and prune empty hex/album dirs.
    for orphan in orphan_files {
        match remove_file_with_lock_retry(&orphan) {
            Ok(true) => stats.orphans_removed += 1,
            Ok(false) | Err(_) => stats.deferred_unlinks += 1,
        }
        progress_done += 1;
        if progress_done % 256 == 0 || progress_done >= total_work {
            on_progress(progress_done, total_work);
        }
    }
    for hex_dir in hex_dirs {
        remove_dir_with_lock_retry(&hex_dir);
    }
    for album_dir in legacy_album_dirs {
        // Non-recursive remove_dir preserves `{album_id}/edit-thumbnails/` if present.
        remove_dir_with_lock_retry(&album_dir);
    }

    // 7. Mark one-shot migration complete when all unlinks succeeded, and checkpoint WAL.
    if stats.deferred_unlinks == 0 {
        store.mark_legacy_migrated()?;
    }
    let _ = store.checkpoint();
    Ok(stats)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_jpeg(seed: u8, payload_len: usize) -> Vec<u8> {
        let mut data = Vec::with_capacity(payload_len.max(16));
        data.extend_from_slice(&[0xFF, 0xD8, 0xFF, 0xE0, 0x00, 0x10]);
        while data.len() + 2 < payload_len.max(16) {
            data.push(seed.wrapping_add((data.len() & 0x7F) as u8));
        }
        data.extend_from_slice(&[0xFF, 0xD9]);
        data
    }

    fn make_thumb(file_id: i64, key: &str, seed: u8, size: usize) -> StoredThumb {
        StoredThumb {
            file_id,
            thumb_key: key.to_string(),
            mime_type: "image/jpeg".to_string(),
            thumb_size: 512,
            thumb_mtime: Some(1_700_000_000 + file_id),
            updated_at: 1_700_000_100,
            data: Arc::new(sample_jpeg(seed, size)),
        }
    }

    #[test]
    fn write_behind_batch_commit_batch_read_and_delete_roundtrip() {
        let dir = std::env::temp_dir().join(format!("lap-thumbdb-rt-{}", uuid::Uuid::new_v4()));
        let db_path = dir.join("thumbnails.db");
        let store = ThumbStore::open_at_path(db_path.clone()).unwrap();

        // Write 150 thumbs asynchronously; verify immediate write-behind RAM visibility
        // BEFORE flush, then flush and re-open to verify durable persistence.
        for i in 1..=150i64 {
            store
                .put_async(make_thumb(i, &format!("k{i:04}"), (i % 251) as u8, 12 * 1024))
                .unwrap();
        }
        assert!(store.has_key(150, "k0150").unwrap());
        assert_eq!(store.get(150).unwrap().unwrap().data.len(), 12 * 1024);

        // Overwrite file_id 7 before flush and delete file_id 9 before flush.
        store.put_async(make_thumb(7, "k0007_v2", 99, 8 * 1024)).unwrap();
        store.delete_many_async(vec![9]).unwrap();
        assert_eq!(store.get(7).unwrap().unwrap().thumb_key, "k0007_v2");
        assert!(store.get(9).unwrap().is_none());

        store.flush().unwrap();
        store.shutdown();
        drop(store);

        // Reopen fresh (empty RAM cache) and verify batch reads & key checks.
        let store2 = ThumbStore::open_at_path(db_path).unwrap();
        let ids: Vec<i64> = (1..=150).collect();
        let fetched = store2.get_many(&ids).unwrap();
        assert_eq!(fetched.len(), 149); // 9 was deleted
        assert_eq!(fetched.get(&7).unwrap().thumb_key, "k0007_v2");
        assert_eq!(fetched.get(&7).unwrap().data.len(), 8 * 1024);
        assert!(!fetched.contains_key(&9));

        let keys = store2.get_keys_many(&[1, 7, 9, 150]).unwrap();
        assert_eq!(keys.get(&1).map(String::as_str), Some("k0001"));
        assert_eq!(keys.get(&7).map(String::as_str), Some("k0007_v2"));
        assert!(!keys.contains_key(&9));
        assert_eq!(keys.get(&150).map(String::as_str), Some("k0150"));

        // Orphan cleanup keeps only file_ids 1..=10 with matching keys.
        let mut valid = HashMap::new();
        for i in 1..=10i64 {
            if i == 7 {
                valid.insert(7, "k0007_v2".to_string());
            } else if i != 9 {
                valid.insert(i, format!("k{i:04}"));
            }
        }
        let (removed, freed) = store2.clean_orphans(valid).unwrap();
        assert_eq!(removed, 140);
        assert!(freed > 0);
        assert_eq!(store2.get_many(&ids).unwrap().len(), 9);

        store2.shutdown();
        drop(store2);
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn corrupt_thumbnails_db_self_heals_automatically() {
        let dir = std::env::temp_dir().join(format!("lap-thumbdb-corrupt-{}", uuid::Uuid::new_v4()));
        fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("thumbnails.db");
        fs::write(&db_path, b"not a valid sqlite database file at all!!").unwrap();

        let store = ThumbStore::open_at_path(db_path.clone()).unwrap();
        store.put_async(make_thumb(1, "recovered", 1, 1024)).unwrap();
        store.flush().unwrap();
        assert_eq!(store.get(1).unwrap().unwrap().thumb_key, "recovered");

        store.shutdown();
        drop(store);
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn one_shot_legacy_migration_moves_loose_and_inline_thumbs_and_preserves_edit_cache() {
        let dir = std::env::temp_dir().join(format!("lap-thumbdb-mig-{}", uuid::Uuid::new_v4()));
        let lib_cache = dir.join("cache").join("default");
        let album_dir = lib_cache.join("1");
        let hex_a = album_dir.join("aa");
        let hex_b = album_dir.join("bb");
        let edit_dir = album_dir.join("edit-thumbnails");
        fs::create_dir_all(&hex_a).unwrap();
        fs::create_dir_all(&hex_b).unwrap();
        fs::create_dir_all(&edit_dir).unwrap();

        let loose_a = sample_jpeg(11, 2048);
        let loose_b = sample_jpeg(22, 3072);
        let inline_c = sample_jpeg(33, 1536);
        fs::write(hex_a.join("aa1111.jpg"), &loose_a).unwrap();
        fs::write(hex_b.join("bb2222.jpg"), &loose_b).unwrap();
        fs::write(hex_b.join("bb9999_orphan.jpg"), sample_jpeg(44, 512)).unwrap();
        fs::write(edit_dir.join("ver1_512"), b"edit-preview-bytes").unwrap();

        let lib_conn = Connection::open_in_memory().unwrap();
        lib_conn
            .execute_batch(
                "CREATE TABLE athumbs (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    file_id INTEGER NOT NULL UNIQUE,
                    error_code INTEGER NOT NULL,
                    thumb_data BLOB,
                    thumb_key TEXT,
                    thumb_mtime INTEGER,
                    thumb_size INTEGER,
                    updated_at INTEGER
                );",
            )
            .unwrap();
        lib_conn
            .execute(
                "INSERT INTO athumbs(file_id, error_code, thumb_data, thumb_key, thumb_mtime, thumb_size, updated_at)
                 VALUES (1, 0, NULL, 'aa1111', 100, 512, 200)",
                [],
            )
            .unwrap();
        lib_conn
            .execute(
                "INSERT INTO athumbs(file_id, error_code, thumb_data, thumb_key, thumb_mtime, thumb_size, updated_at)
                 VALUES (2, 0, NULL, 'bb2222', 101, 512, 201)",
                [],
            )
            .unwrap();
        lib_conn
            .execute(
                "INSERT INTO athumbs(file_id, error_code, thumb_data, thumb_key, thumb_mtime, thumb_size, updated_at)
                 VALUES (3, 0, ?1, 'cc3333', 102, 512, 202)",
                params![&inline_c],
            )
            .unwrap();

        let db_path = lib_cache.join(THUMB_DB_DIR_NAME).join(THUMB_DB_FILE_NAME);
        let store = ThumbStore::open_at_path(db_path.clone()).unwrap();
        assert!(!store.is_legacy_migrated());

        let stats = migrate_legacy_cache_with_conn(&lib_cache, &lib_conn, &store).unwrap();
        assert_eq!(stats.migrated_files, 2);
        assert_eq!(stats.inline_migrated, 1);
        assert_eq!(stats.orphans_removed, 1);
        assert!(store.is_legacy_migrated());

        // All 3 thumbnails are now in thumbnails.db.
        assert_eq!(store.get(1).unwrap().unwrap().data.as_slice(), loose_a.as_slice());
        assert_eq!(store.get(2).unwrap().unwrap().data.as_slice(), loose_b.as_slice());
        assert_eq!(store.get(3).unwrap().unwrap().data.as_slice(), inline_c.as_slice());

        // Inline blob in library.db was cleared.
        let inline_len: Option<i64> = lib_conn
            .query_row("SELECT length(thumb_data) FROM athumbs WHERE file_id = 3", [], |r| r.get(0))
            .unwrap();
        assert_eq!(inline_len, None);

        // Legacy loose files and empty hex buckets are gone, while edit-thumbnails survived.
        assert!(!hex_a.exists());
        assert!(!hex_b.exists());
        assert_eq!(fs::read(edit_dir.join("ver1_512")).unwrap(), b"edit-preview-bytes");

        // Re-opening persists `legacy_migrated = '1'` and skips work cleanly.
        store.shutdown();
        drop(store);
        let store2 = ThumbStore::open_at_path(db_path).unwrap();
        assert!(store2.is_legacy_migrated());
        let stats2 = migrate_legacy_cache_with_conn(&lib_cache, &lib_conn, &store2).unwrap();
        assert_eq!(stats2.migrated_files, 0);

        store2.shutdown();
        drop(store2);
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn deleted_thumbnails_reclaim_disk_space_via_incremental_vacuum() {
        let dir = std::env::temp_dir().join(format!("lap-thumbdb-reclaim-{}", uuid::Uuid::new_v4()));
        let db_path = dir.join("thumbnails.db");
        let store = ThumbStore::open_at_path(db_path.clone()).unwrap();

        // Populate 400 x 35 KB thumbnails (~14 MB).
        let thumbs: Vec<StoredThumb> = (1..=400i64)
            .map(|i| make_thumb(i, &format!("k{i:04}"), (i % 251) as u8, 35 * 1024))
            .collect();
        store.put_batch_sync(thumbs, false).unwrap();
        store.checkpoint().unwrap();
        let size_full = db_files_disk_size(&db_path);
        assert!(size_full >= 13 * 1024 * 1024, "expected >= 13 MiB, got {size_full}");

        // Delete 360 thumbnails (90%) via normal async delete path -> auto incremental vacuum.
        let to_delete: Vec<i64> = (41..=400).collect();
        store.delete_many_async(to_delete).unwrap();
        store.flush().unwrap();
        store.checkpoint().unwrap();
        let size_after_auto = db_files_disk_size(&db_path);
        assert!(
            size_after_auto < size_full / 2,
            "auto incremental_vacuum should shrink DB substantially: before={size_full}, after={size_after_auto}"
        );

        // Clean orphans down to 10 remaining thumbnails -> full incremental vacuum + truncate.
        let mut valid = HashMap::new();
        for i in 1..=10i64 {
            valid.insert(i, format!("k{i:04}"));
        }
        let (removed, _) = store.clean_orphans(valid).unwrap();
        assert_eq!(removed, 30);
        let size_after_clean = db_files_disk_size(&db_path);
        assert!(
            size_after_clean < size_full / 4,
            "clean_orphans should reclaim >75% of disk space: full={size_full}, final={size_after_clean}"
        );

        store.shutdown();
        drop(store);
        fs::remove_dir_all(&dir).unwrap();
    }

    #[cfg(windows)]
    #[test]
    fn legacy_migration_retries_transient_locks_and_defers_persistent_locks() {
        use std::os::windows::fs::OpenOptionsExt;

        let dir = std::env::temp_dir().join(format!("lap-thumbdb-locks-{}", uuid::Uuid::new_v4()));
        let lib_cache = dir.join("cache").join("default");
        let hex_a = lib_cache.join("1").join("aa");
        fs::create_dir_all(&hex_a).unwrap();

        let locked_path = hex_a.join("aa0001.jpg");
        let transient_path = hex_a.join("aa0002.jpg");
        let bytes1 = sample_jpeg(1, 2048);
        let bytes2 = sample_jpeg(2, 2048);
        fs::write(&locked_path, &bytes1).unwrap();
        fs::write(&transient_path, &bytes2).unwrap();

        let lib_conn = Connection::open_in_memory().unwrap();
        lib_conn
            .execute_batch(
                "CREATE TABLE athumbs (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    file_id INTEGER NOT NULL UNIQUE,
                    error_code INTEGER NOT NULL,
                    thumb_data BLOB,
                    thumb_key TEXT,
                    thumb_mtime INTEGER,
                    thumb_size INTEGER,
                    updated_at INTEGER
                );
                INSERT INTO athumbs(file_id, error_code, thumb_data, thumb_key, thumb_mtime, thumb_size, updated_at)
                VALUES (1, 0, NULL, 'aa0001', 100, 512, 200),
                       (2, 0, NULL, 'aa0002', 101, 512, 201);",
            )
            .unwrap();

        // Hold a persistent read-shared lock (allows fs::read, blocks fs::remove_file on Windows)
        // on file 1, and a brief 25ms lock on file 2.
        let persistent_handle = fs::OpenOptions::new()
            .read(true)
            .share_mode(1) // FILE_SHARE_READ only (no FILE_SHARE_DELETE)
            .open(&locked_path)
            .unwrap();
        let transient_handle = fs::OpenOptions::new()
            .read(true)
            .share_mode(1)
            .open(&transient_path)
            .unwrap();
        let releaser = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(25));
            drop(transient_handle);
        });

        let db_path = lib_cache.join(THUMB_DB_DIR_NAME).join(THUMB_DB_FILE_NAME);
        let store = ThumbStore::open_at_path(db_path).unwrap();
        let mut progress_events = Vec::new();
        let stats = migrate_legacy_cache_with_conn_progress(
            &lib_cache,
            &lib_conn,
            &store,
            |done, total| progress_events.push((done, total)),
        )
        .unwrap();
        releaser.join().unwrap();

        assert_eq!(stats.migrated_files, 2);
        assert_eq!(stats.deferred_unlinks, 1, "only the persistently locked file should defer");
        assert!(!transient_path.exists(), "transient lock should clear via retry");
        assert!(locked_path.exists(), "persistently locked file still on disk until unlocked");
        assert!(!store.is_legacy_migrated(), "should defer legacy_migrated flag until unlinks finish");
        assert_eq!(store.get(1).unwrap().unwrap().data.as_slice(), bytes1.as_slice());
        assert_eq!(store.get(2).unwrap().unwrap().data.as_slice(), bytes2.as_slice());
        assert!(!progress_events.is_empty());
        assert_eq!(progress_events.last().copied(), Some((2, 2)));

        // Release lock and re-run: finishes cleanup cleanly and sets legacy_migrated = '1'.
        drop(persistent_handle);
        let stats2 = migrate_legacy_cache_with_conn(&lib_cache, &lib_conn, &store).unwrap();
        assert_eq!(stats2.deferred_unlinks, 0);
        assert!(!locked_path.exists());
        assert!(store.is_legacy_migrated());

        store.shutdown();
        drop(store);
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn env_thumb_db_cross_platform_benchmark() {
        if std::env::var("LAP_TEST_THUMB_DB_BENCH").ok().as_deref() != Some("1") {
            return;
        }
        let count: usize = std::env::var("LAP_TEST_THUMB_DB_COUNT")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(2000);
        let payload_len = 35 * 1024;
        let dir = std::env::temp_dir().join(format!("lap-thumbdb-bench-{}", uuid::Uuid::new_v4()));
        let loose_root = dir.join("loose").join("1");
        let db_path = dir.join("db").join("thumbnails.db");
        fs::create_dir_all(&loose_root).unwrap();

        let payloads: Vec<Vec<u8>> = (0..count)
            .map(|i| sample_jpeg((i % 251) as u8, payload_len))
            .collect();
        let keys: Vec<String> = (0..count)
            .map(|i| format!("{:02x}{:010x}", i & 0xFF, i))
            .collect();

        // 1. Loose-file writes (temp + rename, matching legacy layout)
        let t0 = Instant::now();
        for i in 0..count {
            let bucket = loose_root.join(&keys[i][..2]);
            fs::create_dir_all(&bucket).unwrap();
            let final_path = bucket.join(format!("{}.jpg", keys[i]));
            let tmp_path = bucket.join(format!("{}.jpg.tmp", keys[i]));
            fs::write(&tmp_path, &payloads[i]).unwrap();
            fs::rename(&tmp_path, &final_path).unwrap();
        }
        let loose_write_ms = t0.elapsed().as_secs_f64() * 1000.0;

        // 2. ThumbStore writes (batched WAL + flush + checkpoint)
        let store = ThumbStore::open_at_path(db_path.clone()).unwrap();
        let t0 = Instant::now();
        for i in 0..count {
            store
                .put_async(StoredThumb {
                    file_id: (i + 1) as i64,
                    thumb_key: keys[i].clone(),
                    mime_type: "image/jpeg".to_string(),
                    thumb_size: 512,
                    thumb_mtime: Some(1_700_000_000),
                    updated_at: 1_700_000_000,
                    data: Arc::new(payloads[i].clone()),
                })
                .unwrap();
        }
        store.flush().unwrap();
        let db_write_ms = t0.elapsed().as_secs_f64() * 1000.0;
        store.shutdown();
        drop(store);

        // Pseudo-random read order
        let mut order: Vec<usize> = (0..count).collect();
        let mut rng: u64 = 0x9E37_79B9_7F4A_7C15;
        for i in (1..count).rev() {
            rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let j = (rng as usize) % (i + 1);
            order.swap(i, j);
        }

        // 3. Loose-file random reads
        let t0 = Instant::now();
        let mut loose_bytes = 0usize;
        for &i in &order {
            let p = loose_root.join(&keys[i][..2]).join(format!("{}.jpg", keys[i]));
            loose_bytes += fs::read(&p).unwrap().len();
        }
        let loose_read_ms = t0.elapsed().as_secs_f64() * 1000.0;

        // 4. ThumbStore fresh-reopen random single reads
        let store_single = ThumbStore::open_at_path(db_path.clone()).unwrap();
        let t0 = Instant::now();
        let mut db_bytes = 0usize;
        for &i in &order {
            db_bytes += store_single.get((i + 1) as i64).unwrap().unwrap().data.len();
        }
        let db_single_read_ms = t0.elapsed().as_secs_f64() * 1000.0;
        store_single.shutdown();
        drop(store_single);

        // 5. ThumbStore fresh-reopen batch-100 viewport reads
        let store_batch = ThumbStore::open_at_path(db_path.clone()).unwrap();
        let t0 = Instant::now();
        let mut batch_bytes = 0usize;
        for chunk in order.chunks(100) {
            let ids: Vec<i64> = chunk.iter().map(|&i| (i + 1) as i64).collect();
            let map = store_batch.get_many(&ids).unwrap();
            for t in map.values() {
                batch_bytes += t.data.len();
            }
        }
        let db_batch_read_ms = t0.elapsed().as_secs_f64() * 1000.0;
        store_batch.shutdown();
        drop(store_batch);

        // 6. Cache size check: WalkDir vs stat(thumbnails.db)
        let t0 = Instant::now();
        let walk_bytes: u64 = walkdir::WalkDir::new(&loose_root)
            .into_iter()
            .filter_map(Result::ok)
            .filter(|e| e.file_type().is_file())
            .filter_map(|e| e.metadata().ok())
            .map(|m| m.len())
            .sum();
        let loose_size_ms = t0.elapsed().as_secs_f64() * 1000.0;

        let t0 = Instant::now();
        let db_size_bytes = db_files_disk_size(&db_path);
        let db_size_ms = t0.elapsed().as_secs_f64() * 1000.0;

        assert_eq!(loose_bytes, db_bytes);
        assert_eq!(loose_bytes, batch_bytes);
        println!(
            "[THUMB_DB_BENCH os={} count={} payload={}B]\n  write:  loose={:.1}ms vs db={:.1}ms ({:.2}x)\n  read1:  loose={:.1}ms vs db={:.1}ms ({:.2}x)\n  read100:loose={:.1}ms vs db={:.1}ms ({:.2}x)\n  size:   loose={:.2}ms ({:.1}MB) vs db={:.3}ms ({:.1}MB, {:.0}x)",
            std::env::consts::OS,
            count,
            payload_len,
            loose_write_ms,
            db_write_ms,
            loose_write_ms / db_write_ms,
            loose_read_ms,
            db_single_read_ms,
            loose_read_ms / db_single_read_ms,
            loose_read_ms,
            db_batch_read_ms,
            loose_read_ms / db_batch_read_ms,
            loose_size_ms,
            walk_bytes as f64 / (1024.0 * 1024.0),
            db_size_ms,
            db_size_bytes as f64 / (1024.0 * 1024.0),
            loose_size_ms / db_size_ms.max(0.001)
        );

        let _ = fs::remove_dir_all(&dir);
    }
}
