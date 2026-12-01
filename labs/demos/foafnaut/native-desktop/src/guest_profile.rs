//! Native ownership of a private Lean Guest handle and its Rust file leases.
use foafnaut_native_desktop::{
    guest_files::{GuestFiles, LegacyPodSource},
    guest_host::{GuestHost, LegacySourceHost},
};
use serde_json::Value;
use std::ffi::{CStr, CString, c_char, c_void};
use std::fs::File;
use std::path::Path;
use std::ptr::NonNull;
use std::time::{SystemTime, UNIX_EPOCH};

use crate::engine::Library;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Open = unsafe extern "C" fn(*const GuestHost<'_>, *const u8, usize, u64) -> *mut c_void;
type Call = unsafe extern "C" fn(*mut c_void, *const c_char, u64, u64) -> *mut c_char;
type Import = unsafe extern "C" fn(*mut c_void, *const c_char, u64) -> i32;
type ImportDeno = unsafe extern "C" fn(
    *mut c_void,
    *const LegacySourceHost<'_>,
    *const c_char,
    *const c_char,
    *const c_char,
    u64,
    u64,
) -> i64;
type Free = unsafe extern "C" fn(*mut c_void);

pub(crate) struct GuestProfile {
    state: NonNull<c_void>,
    call: Call,
    close: Free,
    free: Free,
    // The callback context points to the allocation, never to this movable owner.
    _files: Box<GuestFiles>,
    _legacy_lease: File,
}

impl GuestProfile {
    pub(crate) fn open(
        library: &Library,
        directory: &Path,
        legacy_lease: File,
        previous: &str,
    ) -> Result<Self> {
        macro_rules! symbol {
            ($name:literal, $ty:ty) => {{
                // SAFETY: The loaded native renderer defines exactly this C signature.
                // Library uses NODELETE, keeping these functions available on close.
                unsafe { std::mem::transmute::<*mut c_void, $ty>(library.symbol($name)?.as_ptr()) }
            }};
        }
        let open = symbol!(c"web_guest_state_open", Open);
        let call = symbol!(c"web_guest_state_call", Call);
        let import = symbol!(c"web_guest_state_import", Import);
        let close = symbol!(c"web_guest_state_close", Free);
        let free = symbol!(c"web_render_free", Free);
        let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
        let mut files = Box::new(GuestFiles::open(directory)?);
        let seeds = files.seeds()?;
        let seeds = seeds.as_bytes();
        let state = {
            let host = GuestHost::from_lease(&mut files);
            // SAFETY: The bridge copies the callback table and seed bytes. Only the
            // exclusive file context is retained, at the stable Box address.
            unsafe { open(&host, seeds.as_ptr(), seeds.len(), now) }
        };
        let state = Self {
            state: NonNull::new(state).ok_or("the sealed Guest profile could not open")?,
            call,
            close,
            free,
            _files: files,
            _legacy_lease: legacy_lease,
        };
        if !previous.is_empty() {
            let snapshot = CString::new(previous)?;
            // SAFETY: The snapshot is live for this serial native call.
            let imported = unsafe { import(state.state.as_ptr(), snapshot.as_ptr(), now) };
            if imported != 1 {
                return Err("Guest could not import the previous browser profile".into());
            }
        }
        Ok(state)
    }

    pub(crate) fn import_deno(
        &self,
        library: &Library,
        mut source: LegacyPodSource,
        key: Option<&str>,
    ) -> Result<usize> {
        source.distinct_from(&self._files)?;
        // SAFETY: the native renderer exports this exact C signature.
        let import = unsafe {
            std::mem::transmute::<*mut c_void, ImportDeno>(
                library.symbol(c"web_guest_state_import_deno")?.as_ptr(),
            )
        };
        let mut host = [0u8; 256];
        // SAFETY: the array is a valid writable buffer of the supplied size.
        if unsafe { libc::gethostname(host.as_mut_ptr().cast(), host.len()) } != 0 {
            return Err(std::io::Error::last_os_error().into());
        }
        let host = CStr::from_bytes_until_nul(&host)?;
        host.to_str()?;
        let mut nonce = [0; 24];
        GuestFiles::entropy(&mut nonce)?;
        use std::fmt::Write as _;
        let mut token = String::with_capacity(2 * nonce.len());
        for byte in nonce {
            write!(token, "{byte:02x}")?;
        }
        let token = CString::new(token)?;
        let key = key.map(CString::new).transpose()?;
        let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
        let source = LegacySourceHost::from_source(&mut source);
        // SAFETY: the bridge borrows this source lease and inputs for one
        // synchronous serial call. Nothing from this table enters the profile.
        let count = unsafe {
            import(
                self.state.as_ptr(),
                &source,
                key.as_ref().map_or(std::ptr::null(), |key| key.as_ptr()),
                host.as_ptr(),
                token.as_ptr(),
                std::process::id().into(),
                now,
            )
        };
        usize::try_from(count).map_err(|_| {
            "Legacy import refused. Check the source is closed, readable and uses the supplied key.".into()
        })
    }

    pub(crate) fn request(&self, request: Value) -> Result<Value> {
        let now = SystemTime::now().duration_since(UNIX_EPOCH)?;
        let request = CString::new(serde_json::to_vec(&request)?)?;
        // SAFETY: The RAII owner keeps its leases and handle live and is confined
        // to the main thread. These calls are synchronous and serial.
        let response = unsafe {
            (self.call)(
                self.state.as_ptr(),
                request.as_ptr(),
                now.as_secs(),
                u64::try_from(now.as_millis())?,
            )
        };
        let response = NonNull::new(response)
            .ok_or("Guest could not complete the browser profile operation")?;
        // SAFETY: The renderer returns an owned terminated response, even if parsing fails.
        let value = unsafe {
            let value = serde_json::from_slice(CStr::from_ptr(response.as_ptr()).to_bytes());
            (self.free)(response.as_ptr().cast());
            value
        }?;
        Ok(value)
    }
}

impl Drop for GuestProfile {
    fn drop(&mut self) {
        // SAFETY: Rust fields release the file leases after the Lean state closes.
        unsafe { (self.close)(self.state.as_ptr()) };
    }
}
