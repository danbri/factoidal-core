use std::env;
use std::ffi::OsStr;
use std::fs::{self, OpenOptions};
use std::io::{self, Write as _};
use std::os::unix::fs::OpenOptionsExt as _;
use std::path::{Path, PathBuf};

/// A transfer can yield a page or a file effect. Only the page reaches document processing.
pub enum Navigation<T> {
    Page(T),
    Download(Download),
}

/// The engine admitted the response as a file and supplied its safe leaf name.
pub struct Download {
    pub name: String,
    pub url: String,
    pub bytes: Vec<u8>,
}

impl Download {
    pub fn save(self) -> io::Result<()> {
        let directory = env::var_os("FOAFNAUT_DOWNLOADS_DIR")
            .map(PathBuf::from)
            .or_else(|| {
                env::var_os("HOME")
                    .filter(|home| !home.is_empty())
                    .map(|home| PathBuf::from(home).join("Downloads"))
            })
            .filter(|path| !path.as_os_str().is_empty())
            .ok_or_else(|| io::Error::other("missing downloads directory"))?;
        let path = write_download(&directory, &self.name, &self.bytes)?;
        println!(
            "{}",
            serde_json::json!({"type":"foafnaut-native-download","url":self.url,"path":path,
                               "bytes":self.bytes.len()})
        );
        Ok(())
    }
}

fn write_download(directory: &Path, name: &str, bytes: &[u8]) -> io::Result<PathBuf> {
    let name_path = Path::new(name);
    if name_path.file_name() != Some(OsStr::new(name)) {
        return Err(io::Error::other("the download effect has no file name"));
    }
    fs::create_dir_all(directory)?;
    for collision in 0..1000 {
        let path = if collision == 0 {
            directory.join(name)
        } else {
            let (stem, extension) = name.rsplit_once('.').unwrap_or((name, ""));
            let suffix = if extension.is_empty() {
                String::new()
            } else {
                format!(".{extension}")
            };
            directory.join(format!("{stem} ({collision}){suffix}"))
        };
        let mut file = match OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .open(&path)
        {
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
    Err(io::Error::new(
        io::ErrorKind::AlreadyExists,
        "no free download file name",
    ))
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
            Ok(())
        })();
        fs::remove_dir_all(&directory)?;
        result
    }
}
