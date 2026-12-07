//! Cookie and profile snapshot files shared by the desktop and iOS hosts (issue 1473). The host
//! only stores and loads bytes; the engine decides which cookies are persistent and which are
//! expired. Files are private (owner only, regular, one link), replaced atomically.

use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// The same byte boundary as WebState.profileMaxBytes.
const LIMIT: u64 = 16 * 1024 * 1024;

pub fn read_snapshot(path: &Path) -> io::Result<String> {
    let file = match OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
    {
        Ok(file) => file,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(String::new()),
        Err(error) => return Err(error),
    };
    check_file(&file)?;
    let mut snapshot = String::new();
    file.take(LIMIT + 1).read_to_string(&mut snapshot)?;
    if snapshot.is_empty() || snapshot.len() as u64 > LIMIT {
        return Err(io::Error::other("invalid browser profile snapshot size"));
    }
    Ok(snapshot)
}

pub fn replace_snapshot(directory: &Path, name: &str, snapshot: &str) -> Result<()> {
    if snapshot.is_empty() || snapshot.len() as u64 > LIMIT {
        return Err("invalid browser profile snapshot effect size".into());
    }
    let time = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let temporary = directory.join(format!(".{name}-{}-{time}.tmp", std::process::id()));
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&temporary)?;
    let result = (|| -> io::Result<()> {
        file.write_all(snapshot.as_bytes())?;
        file.sync_all()?;
        fs::rename(&temporary, directory.join(name))?;
        File::open(directory)?.sync_all()
    })();
    if result.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    Ok(result?)
}

#[derive(Default)]
struct CookiePending {
    snapshot: Option<String>,
    close: bool,
}

pub struct CookieWriter {
    pending: Arc<(Mutex<CookiePending>, Condvar)>,
    thread: Option<JoinHandle<()>>,
}

impl CookieWriter {
    pub fn start(root: PathBuf) -> io::Result<Self> {
        let pending = Arc::new((Mutex::new(CookiePending::default()), Condvar::new()));
        let shared = Arc::clone(&pending);
        let thread = thread::Builder::new()
            .name("foafnaut-cookies".into())
            .spawn(move || {
                let (state, wake) = &*shared;
                let mut warned = false;
                loop {
                    let waiting = state.lock().expect("cookie writer state");
                    let mut ready = wake
                        .wait_while(waiting, |s| s.snapshot.is_none() && !s.close)
                        .expect("cookie writer state");
                    if !ready.close {
                        (ready, _) = wake
                            .wait_timeout_while(ready, Duration::from_secs(1), |s| !s.close)
                            .expect("cookie writer state");
                    }
                    let snapshot = ready.snapshot.take();
                    let close = ready.close;
                    drop(ready);
                    if let Some(snapshot) = snapshot {
                        if let Err(error) = replace_snapshot(&root, "cookies.txt", &snapshot) {
                            if !warned {
                                eprintln!("Foafnaut could not save cookies: {error}");
                            }
                            warned = true;
                        } else {
                            warned = false;
                        }
                    }
                    if close {
                        break;
                    }
                }
            })?;
        Ok(Self {
            pending,
            thread: Some(thread),
        })
    }
}

impl Drop for CookieWriter {
    fn drop(&mut self) {
        let (state, wake) = &*self.pending;
        state.lock().expect("cookie writer state").close = true;
        wake.notify_one();
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

impl CookieWriter {
    /// Replaces the pending snapshot; the writer thread saves it within about a second.
    pub fn schedule(&self, snapshot: String) {
        let (state, wake) = &*self.pending;
        state.lock().expect("cookie writer state").snapshot = Some(snapshot);
        wake.notify_one();
    }
}

pub fn private(metadata: &fs::Metadata) -> bool {
    // SAFETY: geteuid has no preconditions.
    metadata.uid() == unsafe { libc::geteuid() } && metadata.mode() & 0o077 == 0
}

pub fn check_file(file: &File) -> io::Result<()> {
    let metadata = file.metadata()?;
    if metadata.is_file() && private(&metadata) && metadata.nlink() == 1 {
        Ok(())
    } else {
        Err(io::Error::other(
            "browser profile file is not private and regular",
        ))
    }
}
