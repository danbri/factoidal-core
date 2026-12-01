//! Native ownership of a private Lean Guest handle and its Rust file leases.
use foafnaut_native_desktop::{guest_files::GuestFiles, guest_host::GuestHost};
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
