use std::env;
use std::ffi::OsStr;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write as _};
use std::os::unix::fs::OpenOptionsExt as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

/// A transfer can yield a page or a file effect. Only the page reaches document processing.
pub enum Navigation<T> {
    Page(T),
    Download(Download),
}

/// The engine admitted the response as a file and supplied its safe leaf name.
pub struct Download {
    pub name: String,
    pub url: String,
    data: Data,
}

enum Data {
    Buffered(Vec<u8>),
    Staged(StagedFile),
    Failed(io::Error),
}

impl Download {
    pub fn buffered(name: String, url: String, bytes: Vec<u8>) -> Self {
        Self {
            name,
            url,
            data: Data::Buffered(bytes),
        }
    }

    pub fn failed(name: String, url: String, error: io::Error) -> Self {
        Self {
            name,
            url,
            data: Data::Failed(error),
        }
    }

    pub fn save(self) -> io::Result<PathBuf> {
        let (path, count) = match self.data {
            Data::Buffered(bytes) => (
                write_download(&downloads_directory()?, &self.name, &bytes)?,
                bytes.len(),
            ),
            Data::Staged(file) => (file.publish(&self.name)?, file.count),
            Data::Failed(error) => return Err(error),
        };
        println!(
            "{}",
            serde_json::json!({"type":"foafnaut-native-download","url":self.url,"path":path,"bytes":count})
        );
        Ok(path)
    }

    #[cfg(test)]
    pub fn buffered_bytes(&self) -> Option<&[u8]> {
        match &self.data {
            Data::Buffered(bytes) => Some(bytes),
            Data::Staged(_) | Data::Failed(_) => None,
        }
    }
}

fn downloads_directory() -> io::Result<PathBuf> {
    env::var_os("FOAFNAUT_DOWNLOADS_DIR")
        .map(PathBuf::from)
        .or_else(|| {
            env::var_os("HOME")
                .filter(|home| !home.is_empty())
                .map(|home| PathBuf::from(home).join("Downloads"))
        })
        .filter(|path| !path.as_os_str().is_empty())
        .ok_or_else(|| io::Error::other("missing downloads directory"))
}

pub struct DownloadWriter {
    name: String,
    url: String,
    data: StagedFile,
}

impl DownloadWriter {
    pub fn start(directory: Option<&Path>, name: String, url: String) -> io::Result<Self> {
        checked_name(&name)?;
        let directory = match directory {
            Some(path) => path.to_owned(),
            None => downloads_directory()?,
        };
        Ok(Self {
            name,
            url,
            data: StagedFile::create(directory)?,
        })
    }

    pub fn chunk(&mut self, bytes: &[u8]) -> io::Result<()> {
        self.data.file.write_all(bytes)?;
        self.data.count += bytes.len();
        Ok(())
    }

    pub fn finish(self) -> Download {
        Download {
            name: self.name,
            url: self.url,
            data: Data::Staged(self.data),
        }
    }

    pub fn fail(self, error: io::Error) -> Download {
        Download::failed(self.name, self.url, error)
    }
}

struct StagedFile {
    file: File,
    path: Option<PathBuf>,
    directory: PathBuf,
    count: usize,
}

impl StagedFile {
    fn create(directory: PathBuf) -> io::Result<Self> {
        fs::create_dir_all(&directory)?;
        Self::create_in(directory)
    }

    fn create_in(directory: PathBuf) -> io::Result<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        for _ in 0..1000 {
            let nonce = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = directory.join(format!(".foafnaut-download-{}-{nonce}", std::process::id()));
            match new_file(&path) {
                Ok(file) => {
                    return Ok(Self {
                        file,
                        path: Some(path),
                        directory,
                        count: 0,
                    });
                }
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(error),
            }
        }
        Err(no_free_name())
    }

    fn publish(&self, name: &str) -> io::Result<PathBuf> {
        let staged = self.path.as_deref().ok_or_else(no_free_name)?;
        for collision in 0..1000 {
            let path = named_path(&self.directory, name, collision);
            match fs::hard_link(staged, &path) {
                Ok(()) => return Ok(path),
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(error),
            }
        }
        Err(no_free_name())
    }
}

impl Drop for StagedFile {
    fn drop(&mut self) {
        if let Some(path) = &self.path {
            let _ = fs::remove_file(path);
        }
    }
}

/// Commit to the exact path selected and, when needed, confirmed by the OS save panel.
/// Stage beside the destination so renaming never exposes partial bytes or follows a leaf symlink.
pub(crate) fn replace_selected_file(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let directory = path
        .parent()
        .filter(|_| path.is_absolute() && path.file_name().is_some())
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "invalid save-panel path"))?;
    let mut staged = StagedFile::create_in(directory.to_owned())?;
    staged.file.write_all(bytes)?;
    staged.file.sync_all()?;
    fs::rename(staged.path.as_deref().ok_or_else(no_free_name)?, path)?;
    staged.path = None;
    Ok(())
}

fn checked_name(name: &str) -> io::Result<()> {
    if Path::new(name).file_name() != Some(OsStr::new(name)) {
        return Err(io::Error::other("the download effect has no file name"));
    }
    Ok(())
}

fn named_path(directory: &Path, name: &str, collision: usize) -> PathBuf {
    if collision == 0 {
        return directory.join(name);
    }
    let (stem, extension) = name.rsplit_once('.').unwrap_or((name, ""));
    let suffix = if extension.is_empty() {
        String::new()
    } else {
        format!(".{extension}")
    };
    directory.join(format!("{stem} ({collision}){suffix}"))
}

fn new_file(path: &Path) -> io::Result<File> {
    OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(path)
}

fn no_free_name() -> io::Error {
    io::Error::new(io::ErrorKind::AlreadyExists, "no free download file name")
}

fn write_download(directory: &Path, name: &str, bytes: &[u8]) -> io::Result<PathBuf> {
    checked_name(name)?;
    fs::create_dir_all(directory)?;
    for collision in 0..1000 {
        let path = named_path(directory, name, collision);
        let mut file = match new_file(&path) {
            Ok(file) => file,
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error),
        };
        if let Err(error) = file.write_all(bytes) {
            drop(file);
            fs::remove_file(&path)?;
            return Err(error);
        }
        return Ok(path);
    }
    Err(no_free_name())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt as _;
    use std::time::SystemTime;

    #[test]
    fn download_files_are_private_and_never_clobber_a_collision() -> io::Result<()> {
        let nonce = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .map_err(io::Error::other)?;
        let directory = env::temp_dir().join(format!(
            "foafnaut-download-{}-{}",
            std::process::id(),
            nonce.as_nanos()
        ));
        fs::create_dir(&directory)?;
        let result = (|| {
            fs::write(directory.join("data.bin"), b"existing")?;
            let link = directory.join("data (1).bin");
            std::os::unix::fs::symlink(directory.join("missing"), &link)?;
            let stored = write_download(&directory, "data.bin", b"\0\xff\n")?;
            assert_eq!(stored.file_name(), Some(OsStr::new("data (2).bin")));
            assert_eq!(fs::read(&stored)?, b"\0\xff\n");
            assert_eq!(fs::metadata(&stored)?.permissions().mode() & 0o777, 0o600);
            assert_eq!(fs::read(directory.join("data.bin"))?, b"existing");
            assert!(fs::symlink_metadata(&link)?.is_symlink());
            assert!(!directory.join("missing").exists());
            assert!(write_download(&directory, "../outside.bin", b"bad").is_err());
            let mut pending =
                DownloadWriter::start(Some(&directory), "partial.bin".into(), String::new())?;
            pending.chunk(b"incomplete")?;
            assert_eq!(fs::read_dir(&directory)?.count(), 4);
            drop(pending);
            assert_eq!(fs::read_dir(&directory)?.count(), 3);

            let url = "https://example.net/data.bin";
            let mut pending =
                DownloadWriter::start(Some(&directory), "data.bin".into(), url.into())?;
            pending.chunk(b"incomplete")?;
            pending.data.file = File::open(pending.data.path.as_deref().ok_or_else(no_free_name)?)?;
            let error = pending
                .chunk(b"cannot write to a read-only descriptor")
                .unwrap_err();
            let os_error = error.raw_os_error();
            let failed = pending.fail(error);
            assert_eq!(failed.name, "data.bin");
            assert_eq!(failed.url, url);
            assert_eq!(failed.save().unwrap_err().raw_os_error(), os_error);
            assert_eq!(fs::read(directory.join("data.bin"))?, b"existing");
            assert_eq!(fs::read_dir(&directory)?.count(), 3);

            let mut pending =
                DownloadWriter::start(Some(&directory), "data.bin".into(), url.into())?;
            pending.chunk(b"complete")?;
            let saved = pending.finish().save()?;
            assert_eq!(saved, directory.join("data (3).bin"));
            assert_eq!(fs::read(saved)?, b"complete");
            assert_eq!(fs::read_dir(&directory)?.count(), 4);
            Ok(())
        })();
        fs::remove_dir_all(&directory)?;
        result
    }
}
