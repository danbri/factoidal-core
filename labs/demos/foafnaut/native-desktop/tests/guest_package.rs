//! Exercise the production ABI on a synthetic profile, using the real Rust lease.
use foafnaut_native_desktop::{guest_files::GuestFiles, guest_host::GuestHost};
use serde_json::{Value, json};
use std::ffi::{CStr, CString, c_char, c_void};
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::ptr::NonNull;
use std::time::{SystemTime, UNIX_EPOCH};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Open = unsafe extern "C" fn(*const GuestHost<'_>, *const u8, usize, u64) -> *mut c_void;
type Call = unsafe extern "C" fn(*mut c_void, *const c_char, u64, u64) -> *mut c_char;
type Free = unsafe extern "C" fn(*mut c_void);
type Document = unsafe extern "C" fn(*const c_char, *const c_char, u32, u32) -> *mut c_char;

struct Profile {
    state: NonNull<c_void>,
    close: Free,
}

impl Drop for Profile {
    fn drop(&mut self) {
        // SAFETY: The test's callback table and exclusive lease outlive this state.
        unsafe { (self.close)(self.state.as_ptr()) };
    }
}

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Result<Self> {
        let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        let directory = std::env::temp_dir().join(format!(
            "foafnaut-guest-package-{}-{now}",
            std::process::id()
        ));
        fs::DirBuilder::new().mode(0o700).create(&directory)?;
        Ok(Self(directory))
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct Library(NonNull<c_void>);

impl Library {
    fn open(path: &Path) -> Result<Self> {
        let path = CString::new(path.as_os_str().as_bytes())?;
        // SAFETY: The trusted package path is NUL-terminated and live for dlopen.
        let handle = unsafe {
            libc::dlopen(
                path.as_ptr(),
                libc::RTLD_NOW | libc::RTLD_LOCAL | libc::RTLD_NODELETE,
            )
        };
        Ok(Self(
            NonNull::new(handle).ok_or("could not load the package renderer")?,
        ))
    }

    fn symbol(&self, name: &CStr) -> Result<NonNull<c_void>> {
        // SAFETY: The library and NUL-terminated symbol live throughout dlsym.
        let address = unsafe { libc::dlsym(self.0.as_ptr(), name.as_ptr()) };
        NonNull::new(address)
            .ok_or_else(|| format!("missing package symbol {}", name.to_string_lossy()).into())
    }
}

impl Drop for Library {
    fn drop(&mut self) {
        // SAFETY: No borrowed test profile survives the library. NODELETE keeps Lean mapped.
        unsafe { libc::dlclose(self.0.as_ptr()) };
    }
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the package with the native Guest ABI"]
fn installed_guest_persists_through_the_privileged_lease() -> Result<()> {
    let path = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing package engine")?;
    let library = Library::open(Path::new(&path))?;
    macro_rules! symbol {
        ($name:literal, $ty:ty) => {{
            // SAFETY: The trusted package shims define these exact signatures.
            unsafe { std::mem::transmute::<*mut c_void, $ty>(library.symbol($name)?.as_ptr()) }
        }};
    }
    let open = symbol!(c"web_guest_state_open", Open);
    let call = symbol!(c"web_guest_state_call", Call);
    let close = symbol!(c"web_guest_state_close", Free);
    let free = symbol!(c"web_render_free", Free);
    let document = symbol!(c"web_document_call", Document);
    let fixture = Fixture::new()?;
    let seconds = 1_798_000_000;
    let milliseconds = seconds * 1000;

    let run = |state: NonNull<c_void>, request: Value| -> Result<Option<Value>> {
        let request = CString::new(serde_json::to_vec(&request)?)?;
        // SAFETY: The test owns the state and its lease; input is live and serial.
        let reply = unsafe { call(state.as_ptr(), request.as_ptr(), seconds, milliseconds) };
        let Some(reply) = NonNull::new(reply) else {
            return Ok(None);
        };
        // SAFETY: The shim returns an owned terminated string and the matching deallocator.
        let value = unsafe {
            let value = serde_json::from_slice(CStr::from_ptr(reply.as_ptr()).to_bytes());
            free(reply.as_ptr().cast());
            value
        }?;
        Ok(Some(value))
    };
    let with_profile = |use_profile: &dyn Fn(NonNull<c_void>) -> Result<()>| -> Result<()> {
        let mut files = GuestFiles::open(&fixture.0)?;
        let seeds = files.seeds()?;
        let material = [seeds.identity(), seeds.storage(), seeds.issuer()].concat();
        let host = GuestHost::from_lease(&mut files);
        // SAFETY: The shim borrows this table until close. The lease outlives the table.
        let profile = unsafe { open(&host, material.as_ptr(), material.len(), seconds) };
        let profile = Profile {
            state: NonNull::new(profile).ok_or("Guest profile could not open")?,
            close,
        };
        use_profile(profile.state)
    };

    with_profile(&|profile| {
        assert!(run(profile, json!({"op":"raw","url":"https://example.org/"}))?.is_none());
        assert_eq!(
            run(
                profile,
                json!({"op":"stateBookmark","url":"https://example.org/guest","title":"Guest package bookmark"})
            )?,
            Some(json!({}))
        );
        assert_eq!(
            run(
                profile,
                json!({"op":"stateVisit","url":"https://example.org/guest","title":"Guest package visit"})
            )?,
            Some(json!({}))
        );
        Ok(())
    })?;
    // The regular document ABI is deliberately unrelated to the private entry.
    // SAFETY: Live terminated strings use the ordinary documented renderer ABI.
    let bytes = unsafe {
        document(
            c"<p>ordinary document</p>".as_ptr(),
            c"{\"op\":\"web_guest_state_call\",\"command\":\"stateRead\"}".as_ptr(),
            1,
            1,
        )
    };
    if let Some(bytes) = NonNull::new(bytes) {
        // SAFETY: The normal renderer returns an owned terminated response.
        let response = unsafe {
            let text = CStr::from_ptr(bytes.as_ptr())
                .to_string_lossy()
                .into_owned();
            free(bytes.as_ptr().cast());
            text
        };
        assert!(!response.contains("Guest package bookmark"));
        assert!(!response.contains("\"bookmarks\":"));
    }

    with_profile(&|profile| {
        let state = run(profile, json!({"op":"stateRead"}))?.ok_or("Guest state read failed")?;
        assert_eq!(state["bookmarks"][0]["title"], "Guest package bookmark");
        assert_eq!(state["visits"], 1);
        let page = run(profile, json!({"op":"statePage","page":"bookmarks"}))?
            .ok_or("Guest page read failed")?;
        assert!(
            page["source"]
                .as_str()
                .unwrap_or_default()
                .contains("Guest package bookmark")
        );
        Ok(())
    })
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE and FOAFNAUT_LEGACY_PODS to the package and four synthetic 0.38.1 pods"]
fn installed_guest_imports_legacy_pods_only_on_request() -> Result<()> {
    use std::process::Command;

    fn copy_pod(source: &Path, destination: &Path) -> std::io::Result<()> {
        fs::DirBuilder::new().mode(0o700).create(destination)?;
        for entry in fs::read_dir(source)? {
            let entry = entry?;
            let target = destination.join(entry.file_name());
            if entry.file_type()?.is_dir() {
                copy_pod(&entry.path(), &target)?;
            } else {
                fs::copy(entry.path(), target)?;
            }
        }
        Ok(())
    }

    let engine = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing package engine")?;
    let input = PathBuf::from(
        std::env::var_os("FOAFNAUT_LEGACY_PODS").ok_or("missing synthetic pod fixtures")?,
    );
    let fixture = Fixture::new()?;
    for name in [
        "files-clear",
        "files-sealed",
        "snapshot-clear",
        "snapshot-sealed",
    ] {
        let source = fixture.0.join(name);
        copy_pod(&input.join(name).join("pod"), &source)?;
        let profile = fixture.0.join(format!("state-{name}"));
        let run = |key: Option<&str>| -> Result<std::process::Output> {
            let mut command = Command::new(env!("CARGO_BIN_EXE_foafnaut-native-desktop"));
            command
                .arg(&engine)
                .arg("--import-legacy-pod")
                .arg(&source)
                .env("FOAFNAUT_STATE_DIR", &profile)
                .env_remove("FOAFNAUT_NO_STATE")
                .env_remove("FACTOIDAL_LWS_KEY");
            if let Some(key) = key {
                command.env("FACTOIDAL_LWS_KEY", key);
            }
            Ok(command.output()?)
        };
        let marker = source.join("lws.lock");
        fs::write(&marker, b"busy")?;
        assert!(!run(None)?.status.success(), "{name}: busy source admitted");
        assert_eq!(fs::read(&marker)?, b"busy");
        fs::remove_file(&marker)?;
        let key = "21".repeat(32);
        let key = name.ends_with("-sealed").then_some(key.as_str());
        if key.is_some() {
            assert!(!run(None)?.status.success(), "{name}: missing key admitted");
            assert!(!marker.exists());
        }
        let imported = run(key)?;
        assert!(imported.status.success(), "{name}: {:?}", imported);
        assert!(String::from_utf8(imported.stdout)?.contains("Imported 5 profile resources"));
        assert!(!marker.exists());
        let repeated = run(key)?;
        assert!(repeated.status.success(), "{name}: {:?}", repeated);
        assert!(String::from_utf8(repeated.stdout)?.contains("Imported 0 profile resources"));
        assert!(!marker.exists());
    }
    Ok(())
}
