//! Native file effects for the Lean Guest pod. A handle owns an exclusive
//! lease and an open directory descriptor throughout the pod lifecycle.

use std::collections::BTreeMap;
use std::ffi::{CString, c_int};
use std::fs::{DirBuilder, File, Metadata, OpenOptions};
use std::io::{self, Read, Write};
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::path::Path;

use serde::Deserialize;

const KEYS: &str = "guest-keys";
const KEY_TEMP: &str = "guest-keys.tmp";
const KEY_FORMAT: &[u8] = b"foafnaut-guest-1\n";
const SEED_BYTES: usize = 64 + 32 + 64;
const NO_LINKS: c_int = libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_NONBLOCK;

/// The seeds from which Lean creates the Guest did:key, LWS storage key and
/// private issuer. Fresh nonce entropy is supplied separately.
pub struct GuestSeeds {
    bytes: [u8; SEED_BYTES],
}

impl GuestSeeds {
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn identity(&self) -> &[u8] {
        &self.bytes[..64]
    }

    pub fn storage(&self) -> &[u8] {
        &self.bytes[64..96]
    }

    pub fn issuer(&self) -> &[u8] {
        &self.bytes[96..]
    }
}

/// The existing Lean LWS file-plan operations and byte ranges.
#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "camelCase")]
pub enum FileEffect {
    Write {
        path: String,
        temp: String,
        offset: usize,
        length: usize,
    },
    Append {
        path: String,
        offset: usize,
        length: usize,
    },
    Remove {
        path: String,
    },
    Rename {
        from: String,
        to: String,
    },
}

pub struct GuestFiles {
    directory: File,
    _lease: File,
}

impl GuestFiles {
    /// Takes the browser's native profile directory, for example
    /// `XDG_DATA_HOME/foafnaut/bubblewrap`. The Guest pod has its own
    /// subdirectory and lease.
    pub fn open(profile_directory: &Path) -> io::Result<Self> {
        if !profile_directory.is_absolute() {
            return Err(invalid("Guest profile path must be absolute"));
        }
        DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(profile_directory)?;
        let root = OpenOptions::new()
            .read(true)
            .custom_flags(NO_LINKS | libc::O_DIRECTORY)
            .open(profile_directory)?;
        check_dir(&root)?;
        let directory = directory_at(&root, c"guest-pod", true)?;
        let lease = open_at(&directory, c"lock", libc::O_RDWR | libc::O_CREAT)?;
        check_file(&lease)?;
        // SAFETY: the descriptor stays live until this GuestFiles drops.
        status(unsafe { libc::flock(lease.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) })?;
        Ok(Self {
            directory,
            _lease: lease,
        })
    }

    /// Open the existing generated seeds, or provision them on a fresh pod.
    /// A durable pod with absent or damaged key material is refused.
    pub fn seeds(&self) -> io::Result<GuestSeeds> {
        let record_size = KEY_FORMAT.len() + SEED_BYTES;
        if let Some(record) = self.read_file(KEYS, record_size)? {
            let keys = record
                .strip_prefix(KEY_FORMAT)
                .and_then(|bytes| bytes.try_into().ok())
                .ok_or_else(|| invalid("invalid Guest key record"))?;
            return Ok(GuestSeeds { bytes: keys });
        }
        for path in [
            c"lws-files.json",
            c"lws-journal",
            c"lws-state.json",
            c"lws-state.json.migrated",
            c"bodies",
        ] {
            if open_at(&self.directory, path, libc::O_RDONLY)
                .optional()?
                .is_some()
            {
                return Err(invalid("Guest pod exists but its keys are missing"));
            }
        }
        let mut bytes = [0; SEED_BYTES];
        Self::entropy(&mut bytes)?;
        let mut record = Vec::with_capacity(record_size);
        record.extend_from_slice(KEY_FORMAT);
        record.extend_from_slice(&bytes);
        self.replace(KEYS, KEY_TEMP, &record)?;
        Ok(GuestSeeds { bytes })
    }

    /// Fill a region from the operating system's entropy source.
    pub fn entropy(bytes: &mut [u8]) -> io::Result<()> {
        getrandom::getrandom(bytes).map_err(io::Error::other)
    }

    pub fn read(&self, path: &str, limit: usize) -> io::Result<Option<Vec<u8>>> {
        check_effect_path(path)?;
        self.read_file(path, limit)
    }

    fn read_file(&self, path: &str, limit: usize) -> io::Result<Option<Vec<u8>>> {
        Ok(read_bounded(self.file(path)?, limit)?.map(|(data, _)| data))
    }

    fn file(&self, path: &str) -> io::Result<Option<File>> {
        let Some((parent, name)) = self.parent(path, false).optional()? else {
            return Ok(None);
        };
        let Some(file) = open_at(&parent, &name, libc::O_RDONLY).optional()? else {
            return Ok(None);
        };
        check_file(&file)?;
        Ok(Some(file))
    }

    /// Replay the Lean plan in order. An error after a disk effect
    /// requires the Lean handle to close and reload durable state.
    pub fn apply(&self, effects: &[FileEffect], bytes: &[u8]) -> io::Result<()> {
        let mut position = 0;
        for effect in effects {
            match effect {
                FileEffect::Write {
                    path,
                    temp,
                    offset,
                    length,
                } => {
                    check_effect_path(path)?;
                    check_effect_path(temp)?;
                    if path == temp || Path::new(path).parent() != Path::new(temp).parent() {
                        return Err(invalid("Guest atomic write needs a sibling temporary file"));
                    }
                    position = check_range(*offset, *length, position, bytes.len())?;
                }
                FileEffect::Append {
                    path,
                    offset,
                    length,
                } => {
                    check_effect_path(path)?;
                    position = check_range(*offset, *length, position, bytes.len())?;
                }
                FileEffect::Remove { path } => check_effect_path(path)?,
                FileEffect::Rename { from, to } => {
                    check_effect_path(from)?;
                    check_effect_path(to)?;
                }
            }
        }
        if position != bytes.len() {
            return Err(invalid("Guest file plan has unused bytes"));
        }
        for effect in effects {
            match effect {
                FileEffect::Write {
                    path,
                    temp,
                    offset,
                    length,
                } => {
                    self.replace(path, temp, &bytes[*offset..*offset + *length])?;
                }
                FileEffect::Append {
                    path,
                    offset,
                    length,
                } => {
                    let (parent, name) = self.parent(path, true)?;
                    let mut file = open_at(
                        &parent,
                        &name,
                        libc::O_WRONLY | libc::O_CREAT | libc::O_APPEND,
                    )?;
                    check_file(&file)?;
                    file.write_all(&bytes[*offset..*offset + *length])?;
                    file.sync_all()?;
                    parent.sync_all()?;
                }
                FileEffect::Remove { path } => {
                    if let Some((parent, name)) = self.parent(path, false).optional()? {
                        remove(&parent, &name)?;
                    }
                }
                FileEffect::Rename { from, to } => {
                    if let Some((source, name)) = self.parent(from, false).optional()?
                        && regular_file_present(&source, &name)?
                    {
                        let (destination, target) = self.parent(to, true)?;
                        regular_file_present(&destination, &target)?;
                        rename(&source, &name, &destination, &target)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn parent(&self, relative: &str, create: bool) -> io::Result<(File, CString)> {
        relative_parent(&self.directory, relative, |parent, name| {
            directory_at(parent, name, create)
        })
    }

    fn replace(&self, path: &str, temp: &str, bytes: &[u8]) -> io::Result<()> {
        let (parent, name) = self.parent(path, true)?;
        let temporary = c_path(temp.rsplit('/').next().unwrap_or_default())?;
        regular_file_present(&parent, &name)?;
        remove(&parent, &temporary)?;
        let mut file = open_at(
            &parent,
            &temporary,
            libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL,
        )?;
        let result = (|| {
            check_file(&file)?;
            file.write_all(bytes)?;
            file.sync_all()?;
            rename(&parent, &temporary, &parent, &name)
        })();
        if result.is_err() {
            let _ = remove(&parent, &temporary);
        }
        result
    }
}

/// A user-selected closed 0.38.x pod. Only its exclusive writer marker
/// is created; the source data is opened and read relative to the descriptor.
pub struct LegacyPodSource {
    directory: File,
    marker: Option<(CString, File, Generation)>,
    observed: BTreeMap<String, Option<Generation>>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct Generation {
    device: u64,
    inode: u64,
    length: u64,
    modified: (i64, i64),
    changed: (i64, i64),
}

impl From<Metadata> for Generation {
    fn from(metadata: Metadata) -> Self {
        Self {
            device: metadata.dev(),
            inode: metadata.ino(),
            length: metadata.size(),
            modified: (metadata.mtime(), metadata.mtime_nsec()),
            changed: (metadata.ctime(), metadata.ctime_nsec()),
        }
    }
}

impl LegacyPodSource {
    pub fn open(path: &Path) -> io::Result<Self> {
        let directory = OpenOptions::new()
            .read(true)
            .custom_flags(NO_LINKS | libc::O_DIRECTORY)
            .open(path)?;
        check_legacy_owner(&directory)?;
        Ok(Self {
            directory,
            marker: None,
            observed: BTreeMap::new(),
        })
    }

    pub fn take_lease(&mut self, name: &str, contents: &str) -> io::Result<()> {
        if self.marker.is_some() || name != "lws.lock" {
            return Err(invalid("invalid legacy pod lease"));
        }
        let name = c_path(name)?;
        let mut marker = open_at(
            &self.directory,
            &name,
            libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL,
        )?;
        let result = marker
            .write_all(contents.as_bytes())
            .and_then(|()| marker.sync_all());
        let generation = marker.metadata()?.into();
        self.marker = Some((name, marker, generation));
        result
    }

    pub fn read(&mut self, path: &str, limit: usize) -> io::Result<Option<Vec<u8>>> {
        self.check_lease()?;
        let value = read_bounded(self.source_file(path)?, limit)?;
        let generation = value.as_ref().map(|(_, generation)| *generation);
        if let Some(previous) = self.observed.insert(path.to_owned(), generation)
            && previous != generation
        {
            return Err(invalid("legacy pod changed while reading"));
        }
        Ok(value.map(|(data, _)| data))
    }

    pub fn verify(&self) -> io::Result<()> {
        self.check_lease()?;
        for (path, original) in &self.observed {
            let current = self
                .source_file(path)?
                .map(|file| file.metadata().map(Generation::from))
                .transpose()?;
            if current != *original {
                return Err(invalid("legacy pod changed while reading"));
            }
        }
        self.check_lease()
    }

    pub fn distinct_from(&self, destination: &GuestFiles) -> io::Result<()> {
        let source = self.directory.metadata()?;
        let target = destination.directory.metadata()?;
        if (source.dev(), source.ino()) == (target.dev(), target.ino()) {
            return Err(invalid("legacy pod is the current Guest destination"));
        }
        Ok(())
    }

    fn source_file(&self, path: &str) -> io::Result<Option<File>> {
        let Some((parent, name)) = relative_parent(&self.directory, path, |parent, name| {
            let directory = open_at(parent, name, libc::O_RDONLY | libc::O_DIRECTORY)?;
            check_legacy_owner(&directory)?;
            Ok(directory)
        })
        .optional()?
        else {
            return Ok(None);
        };
        let Some(file) = open_at(&parent, &name, libc::O_RDONLY).optional()? else {
            return Ok(None);
        };
        let metadata = file.metadata()?;
        if !metadata.is_file() || metadata.nlink() != 1 {
            return Err(invalid("legacy source file is not regular"));
        }
        check_legacy_owner(&file)?;
        Ok(Some(file))
    }

    fn check_lease(&self) -> io::Result<()> {
        let (name, _held, expected) = self
            .marker
            .as_ref()
            .ok_or_else(|| invalid("legacy lease is not held"))?;
        let current = open_at(&self.directory, name, libc::O_RDONLY)?;
        if Generation::from(current.metadata()?) != *expected {
            return Err(invalid("legacy pod lease changed"));
        }
        Ok(())
    }
}

impl Drop for LegacyPodSource {
    fn drop(&mut self) {
        if self.check_lease().is_ok()
            && let Some((name, _, _)) = &self.marker
        {
            let _ = remove(&self.directory, name);
        }
    }
}

fn relative_parent(
    root: &File,
    relative: &str,
    open_child: impl Fn(&File, &std::ffi::CStr) -> io::Result<File>,
) -> io::Result<(File, CString)> {
    check_path(relative)?;
    let mut parts = relative.split('/').peekable();
    let mut directory = root.try_clone()?;
    while let Some(part) = parts.next() {
        let name = c_path(part)?;
        if parts.peek().is_none() {
            return Ok((directory, name));
        }
        directory = open_child(&directory, &name)?;
    }
    Err(invalid("empty Guest file path"))
}

fn read_bounded(file: Option<File>, limit: usize) -> io::Result<Option<(Vec<u8>, Generation)>> {
    let Some(mut file) = file else {
        return Ok(None);
    };
    let before = Generation::from(file.metadata()?);
    let cap = u64::try_from(limit)
        .ok()
        .and_then(|n| n.checked_add(1))
        .ok_or_else(|| invalid("invalid Guest read byte limit"))?;
    if before.length >= cap {
        return Err(invalid("Guest file exceeds its read byte limit"));
    }
    let mut bytes = Vec::new();
    (&mut file).take(cap).read_to_end(&mut bytes)?;
    if bytes.len() > limit {
        return Err(invalid("Guest file exceeds its read byte limit"));
    }
    if Generation::from(file.metadata()?) != before {
        return Err(invalid("Guest file changed while reading"));
    }
    Ok(Some((bytes, before)))
}

fn check_legacy_owner(file: &File) -> io::Result<()> {
    let metadata = file.metadata()?;
    // Legacy directories may be readable by others, but the importer only
    // accepts data and directories writable by this user alone.
    // SAFETY: geteuid has no preconditions.
    if metadata.uid() != unsafe { libc::geteuid() } || metadata.mode() & 0o022 != 0 {
        return Err(invalid("legacy pod is owned or writable by another user"));
    }
    check_acl(file)
}

fn invalid(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

fn check_path(path: &str) -> io::Result<()> {
    if path.contains(['\\', '\0']) || path.split('/').any(|part| matches!(part, "" | "." | "..")) {
        return Err(invalid("invalid Guest file plan path"));
    }
    Ok(())
}

fn check_effect_path(path: &str) -> io::Result<()> {
    check_path(path)?;
    if matches!(path, KEYS | KEY_TEMP | "lock") {
        return Err(invalid("Guest file effect names a host-owned file"));
    }
    Ok(())
}

fn check_range(off: usize, len: usize, position: usize, size: usize) -> io::Result<usize> {
    off.checked_add(len)
        .filter(|end| off == position && *end <= size)
        .ok_or_else(|| invalid("invalid Guest file plan byte range"))
}

fn c_path(path: &str) -> io::Result<CString> {
    CString::new(path).map_err(|_| invalid("invalid Guest filename"))
}

fn status(code: c_int) -> io::Result<()> {
    if code == 0 {
        Ok(())
    } else {
        Err(io::Error::last_os_error())
    }
}

fn open_at(dir: &File, name: &std::ffi::CStr, flags: c_int) -> io::Result<File> {
    // SAFETY: the live descriptor and NUL-terminated component are borrowed.
    let fd = unsafe {
        libc::openat(
            dir.as_raw_fd(),
            name.as_ptr(),
            flags | NO_LINKS,
            0o600 as libc::c_uint,
        )
    };
    if fd < 0 {
        Err(io::Error::last_os_error())
    } else {
        // SAFETY: openat returned a fresh owned descriptor.
        Ok(unsafe { File::from_raw_fd(fd) })
    }
}

fn directory_at(dir: &File, name: &std::ffi::CStr, create: bool) -> io::Result<File> {
    let mut child = open_at(dir, name, libc::O_RDONLY | libc::O_DIRECTORY);
    if create
        && child
            .as_ref()
            .is_err_and(|e| e.kind() == io::ErrorKind::NotFound)
    {
        // SAFETY: the string is a single component under the live parent.
        let result = status(unsafe { libc::mkdirat(dir.as_raw_fd(), name.as_ptr(), 0o700) });
        match result {
            Ok(()) => dir.sync_all()?,
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
        child = open_at(dir, name, libc::O_RDONLY | libc::O_DIRECTORY);
    }
    let child = child?;
    check_dir(&child)?;
    Ok(child)
}

fn private(metadata: &std::fs::Metadata) -> bool {
    // SAFETY: geteuid has no preconditions.
    metadata.uid() == unsafe { libc::geteuid() } && metadata.mode() & 0o077 == 0
}

fn check_dir(dir: &File) -> io::Result<()> {
    let metadata = dir.metadata()?;
    if metadata.is_dir() && private(&metadata) {
        check_acl(dir)
    } else {
        Err(invalid("Guest directory is not private"))
    }
}

fn check_file(file: &File) -> io::Result<()> {
    let metadata = file.metadata()?;
    if metadata.is_file() && private(&metadata) && metadata.nlink() == 1 {
        check_acl(file)
    } else {
        Err(invalid("Guest file is not private and regular"))
    }
}

// Darwin extended ACLs can grant access beyond the Unix permission bits.
// Linux POSIX ACLs restrict all non-owner named entries with the group mask,
// already checked by private().
#[cfg(target_os = "macos")]
fn check_acl(file: &File) -> io::Result<()> {
    use std::ffi::c_void;
    use std::ptr::null_mut;

    const ACL_TYPE_EXTENDED: c_int = 0x100;
    const ACL_FIRST_ENTRY: c_int = 0;
    const ACL_NEXT_ENTRY: c_int = -1;
    const ACL_EXTENDED_DENY: c_int = 2;

    unsafe extern "C" {
        fn acl_get_fd_np(fd: c_int, kind: c_int) -> *mut c_void;
        fn acl_get_entry(acl: *mut c_void, index: c_int, entry: *mut *mut c_void) -> c_int;
        fn acl_get_tag_type(entry: *mut c_void, tag: *mut c_int) -> c_int;
        fn acl_free(acl: *mut c_void) -> c_int;
    }

    // SAFETY: the fd remains open. A non-null return owns a copied ACL.
    let acl = unsafe { acl_get_fd_np(file.as_raw_fd(), ACL_TYPE_EXTENDED) };
    if acl.is_null() {
        let error = io::Error::last_os_error();
        return if error.raw_os_error() == Some(libc::ENOENT) {
            Ok(())
        } else {
            Err(error)
        };
    }
    let result = (|| {
        let mut index = ACL_FIRST_ENTRY;
        loop {
            let mut entry = null_mut();
            // SAFETY: the ACL is live and entry is a valid out pointer.
            let code = unsafe { acl_get_entry(acl, index, &mut entry) };
            if code != 0 {
                let error = io::Error::last_os_error();
                return if error.raw_os_error() == Some(libc::EINVAL) {
                    Ok(())
                } else {
                    Err(error)
                };
            }
            let mut tag = 0;
            // SAFETY: the successful lookup borrows a live entry from acl.
            status(unsafe { acl_get_tag_type(entry, &mut tag) })?;
            if tag != ACL_EXTENDED_DENY {
                return Err(invalid(
                    "Guest file or directory has an access-granting ACL",
                ));
            }
            index = ACL_NEXT_ENTRY;
        }
    })();
    // SAFETY: the ACL was obtained above and is no longer referenced.
    unsafe { acl_free(acl) };
    result
}

#[cfg(not(target_os = "macos"))]
fn check_acl(_file: &File) -> io::Result<()> {
    Ok(())
}

fn regular_file_present(dir: &File, name: &std::ffi::CStr) -> io::Result<bool> {
    let Some(file) = open_at(dir, name, libc::O_RDONLY).optional()? else {
        return Ok(false);
    };
    check_file(&file)?;
    Ok(true)
}

fn remove(dir: &File, name: &std::ffi::CStr) -> io::Result<()> {
    if regular_file_present(dir, name)? {
        // SAFETY: both arguments remain live for this descriptor-relative unlink.
        status(unsafe { libc::unlinkat(dir.as_raw_fd(), name.as_ptr(), 0) })?;
        dir.sync_all()?;
    }
    Ok(())
}

fn rename(
    from: &File,
    source: &std::ffi::CStr,
    to: &File,
    target: &std::ffi::CStr,
) -> io::Result<()> {
    // SAFETY: descriptors and NUL-terminated component names remain live.
    status(unsafe {
        libc::renameat(
            from.as_raw_fd(),
            source.as_ptr(),
            to.as_raw_fd(),
            target.as_ptr(),
        )
    })?;
    to.sync_all()?;
    if from.as_raw_fd() != to.as_raw_fd() {
        from.sync_all()?;
    }
    Ok(())
}

trait MissingFile<T> {
    fn optional(self) -> io::Result<Option<T>>;
}

impl<T> MissingFile<T> for io::Result<T> {
    fn optional(self) -> io::Result<Option<T>> {
        match self {
            Ok(value) => Ok(Some(value)),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(error),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::os::unix::fs::symlink;
    use std::path::PathBuf;

    struct Fixture {
        root: PathBuf,
        profile: PathBuf,
    }

    impl Fixture {
        fn new() -> io::Result<Self> {
            let mut nonce = [0; 16];
            GuestFiles::entropy(&mut nonce)?;
            let root = std::env::temp_dir().join(format!(
                "foafnaut-guest-{}-{:032x}",
                std::process::id(),
                u128::from_le_bytes(nonce)
            ));
            DirBuilder::new().mode(0o700).create(&root)?;
            let profile = root.join("bubblewrap");
            Ok(Self { root, profile })
        }

        fn pod(&self) -> PathBuf {
            self.profile.join("guest-pod")
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.root);
        }
    }

    #[test]
    fn seeds_stay_private_stable_and_distinct_from_legacy_storage() -> io::Result<()> {
        let fixture = Fixture::new()?;
        let legacy = fixture.root.join("lws-state.json");
        fs::write(&legacy, b"legacy")?;
        let guest = GuestFiles::open(&fixture.profile)?;
        let first = guest.seeds()?;
        assert_eq!(first.identity().len(), 64);
        assert_eq!(first.storage().len(), 32);
        assert_eq!(first.issuer().len(), 64);
        assert_ne!(first.identity(), first.issuer());
        assert_eq!(
            fs::metadata(fixture.pod().join(KEYS))?.mode() & 0o777,
            0o600
        );
        assert_eq!(fs::metadata(fixture.pod())?.mode() & 0o777, 0o700);
        assert!(guest.read(KEYS, 200).is_err());
        assert!(
            guest
                .apply(&[FileEffect::Remove { path: KEYS.into() }], &[])
                .is_err()
        );
        assert_eq!(
            GuestFiles::open(&fixture.profile).err().map(|e| e.kind()),
            Some(io::ErrorKind::WouldBlock),
        );
        drop(guest);
        let again = GuestFiles::open(&fixture.profile)?.seeds()?;
        assert!(first.bytes == again.bytes);
        assert_eq!(fs::read(legacy)?, b"legacy");
        Ok(())
    }

    #[test]
    fn an_existing_pod_never_generates_replacement_keys() -> io::Result<()> {
        let fixture = Fixture::new()?;
        let guest = GuestFiles::open(&fixture.profile)?;
        guest.replace("lws-files.json", "lws-files.json.tmp", b"existing metadata")?;
        assert!(guest.seeds().is_err());
        assert!(!fixture.pod().join(KEYS).exists());
        guest.replace(KEYS, KEY_TEMP, b"incomplete record")?;
        assert!(guest.seeds().is_err());
        assert_eq!(
            guest.read_file(KEYS, 50)?.as_deref(),
            Some(&b"incomplete record"[..])
        );
        assert_eq!(
            guest.read("lws-files.json", 32)?.as_deref(),
            Some(&b"existing metadata"[..])
        );
        Ok(())
    }

    #[test]
    fn lws_plan_applies_binary_regions_and_recovers_a_stale_temporary_file() -> io::Result<()> {
        let fixture = Fixture::new()?;
        let guest = GuestFiles::open(&fixture.profile)?;
        guest.replace("lws-state.json", "lws-state.json.tmp", b"snapshot")?;
        guest.replace("lws-files.json.tmp", "initial.tmp", b"stale")?;
        let plan: Vec<FileEffect> = serde_json::from_str(
            r#"[
             {"op":"write","path":"bodies/00/0000000000000000","temp":"bodies/00/0000000000000000.tmp","offset":0,"length":3},
             {"op":"write","path":"lws-files.json","temp":"lws-files.json.tmp","offset":3,"length":1},
             {"op":"append","path":"lws-journal","offset":4,"length":2},
             {"op":"rename","from":"lws-state.json","to":"lws-state.json.migrated"},
             {"op":"remove","path":"bodies/01/missing"}
            ]"#,
        )?;
        guest.apply(&plan, &[0, 255, 9, 4, 20, 30])?;
        guest.apply(
            &[FileEffect::Append {
                path: "lws-journal".into(),
                offset: 0,
                length: 1,
            }],
            &[40],
        )?;
        assert_eq!(guest.read("lws-files.json", 1)?, Some(vec![4]));
        assert_eq!(guest.read("lws-journal", 3)?, Some(vec![20, 30, 40]));
        assert!(guest.read("lws-journal", 2).is_err());
        assert_eq!(
            guest.read("bodies/00/0000000000000000", 3)?,
            Some(vec![0, 255, 9])
        );
        assert_eq!(guest.read("lws-state.json", 10)?, None);
        assert_eq!(
            guest.read("lws-state.json.migrated", 10)?.as_deref(),
            Some(&b"snapshot"[..])
        );
        assert_eq!(guest.read("lws-files.json.tmp", 10)?, None);
        Ok(())
    }

    #[test]
    fn effects_reject_traversal_symlinks_and_hardlinks() -> io::Result<()> {
        let fixture = Fixture::new()?;
        let guest = GuestFiles::open(&fixture.profile)?;
        let outside = fixture.root.join("elsewhere");
        DirBuilder::new().mode(0o700).create(&outside)?;
        let keep = outside.join("keep");
        let mut private = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&keep)?;
        private.write_all(b"unchanged")?;
        symlink(&outside, fixture.pod().join("bodies"))?;
        fs::hard_link(&keep, fixture.pod().join("hardlink"))?;
        assert!(guest.read("../elsewhere/keep", 10).is_err());
        assert!(guest.read("bodies/keep", 10).is_err());
        assert!(guest.read("hardlink", 10).is_err());
        let write = FileEffect::Write {
            path: "safe".into(),
            temp: "safe.tmp".into(),
            offset: 0,
            length: 1,
        };
        let traversal = FileEffect::Remove {
            path: "../elsewhere/keep".into(),
        };
        assert!(guest.apply(&[write, traversal], b"x").is_err());
        assert_eq!(guest.read("safe", 1)?, None);
        let untrusted_parent = FileEffect::Write {
            path: "bodies/keep".into(),
            temp: "bodies/keep.tmp".into(),
            offset: 0,
            length: 1,
        };
        assert!(guest.apply(&[untrusted_parent], b"x").is_err());
        assert_eq!(fs::read(keep)?, b"unchanged");
        Ok(())
    }

    #[test]
    fn legacy_source_refuses_a_held_marker_and_detects_input_changes() -> io::Result<()> {
        let fixture = Fixture::new()?;
        let old = fixture.root.join("old-pod");
        DirBuilder::new().mode(0o750).create(&old)?;
        let marker = old.join("lws.lock");
        let body = old.join("lws-state.json");
        fs::write(&body, b"original")?;
        fs::write(&marker, b"other writer")?;
        let mut source = LegacyPodSource::open(&old)?;
        assert_eq!(
            source.take_lease("lws.lock", "import").unwrap_err().kind(),
            io::ErrorKind::AlreadyExists
        );
        drop(source);
        assert_eq!(fs::read(&marker)?, b"other writer");
        fs::remove_file(&marker)?;

        let mut source = LegacyPodSource::open(&old)?;
        source.take_lease("lws.lock", "import")?;
        assert!(source.read("lws-state.json", 7).is_err());
        assert_eq!(
            source.read("lws-state.json", 8)?.as_deref(),
            Some(&b"original"[..])
        );
        assert_eq!(source.read("lws-files.json", 8)?, None);
        assert!(source.read("../elsewhere", 8).is_err());
        symlink(&body, old.join("linked"))?;
        assert!(source.read("linked", 8).is_err());
        source.verify()?;

        let replacement = old.join("replacement");
        fs::write(&replacement, b"replaced")?;
        fs::rename(&replacement, &body)?;
        assert!(source.verify().is_err());
        drop(source);
        assert!(!marker.exists());
        assert_eq!(fs::read(&body)?, b"replaced");
        Ok(())
    }

    #[test]
    fn legacy_source_never_removes_a_replaced_marker() -> io::Result<()> {
        let fixture = Fixture::new()?;
        let mut source = LegacyPodSource::open(&fixture.root)?;
        source.take_lease("lws.lock", "import")?;
        let marker = fixture.root.join("lws.lock");
        let replacement = fixture.root.join("replacement");
        fs::write(&replacement, b"another marker")?;
        fs::rename(&replacement, &marker)?;
        assert!(source.verify().is_err());
        drop(source);
        assert_eq!(fs::read(marker)?, b"another marker");
        Ok(())
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn inherited_and_explicit_apple_acl_grants_are_refused_even_with_private_mode() -> io::Result<()>
    {
        let fixture = Fixture::new()?;
        let guest = GuestFiles::open(&fixture.profile)?;
        guest.seeds()?;
        let key_path = fixture.pod().join(KEYS);
        let chmod = |acl: &str, path: &Path| {
            std::process::Command::new("/bin/chmod")
                .args(["+a", acl])
                .arg(path)
                .status()
        };
        assert!(chmod("everyone allow read", &key_path)?.success());
        assert_eq!(fs::metadata(key_path)?.mode() & 0o777, 0o600);
        assert!(guest.seeds().is_err());
        drop(guest);
        assert!(
            chmod(
                "everyone allow list,file_inherit,directory_inherit",
                &fixture.pod()
            )?
            .success()
        );
        assert!(GuestFiles::open(&fixture.profile).is_err());
        Ok(())
    }
}
