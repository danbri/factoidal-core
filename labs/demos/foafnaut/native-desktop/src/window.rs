use std::ffi::{CStr, CString, c_char, c_void};
use std::path::Path;
use std::ptr::NonNull;
use std::time::Duration;

use raw_window_handle::{RawDisplayHandle, RawWindowHandle};

use crate::engine::Library;
use crate::navigation::Clipboard;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[repr(C)]
#[derive(Default)]
pub struct Event {
    pub kind: u32,
    pub a: i32,
    pub b: i32,
    pub time: u32,
    pub flags: u32,
}

struct ClipboardFunctions {
    copy: unsafe extern "C" fn() -> *mut c_char,
    write: unsafe extern "C" fn(*const c_char) -> i32,
    free: unsafe extern "C" fn(*mut c_void),
}

pub struct Window {
    _library: Library,
    display: RawDisplayHandle,
    window: RawWindowHandle,
    pump: unsafe extern "C" fn(),
    next: unsafe extern "C" fn(*mut Event) -> i32,
    wait: unsafe extern "C" fn(f64) -> i32,
    show: unsafe extern "C" fn(),
    hide: unsafe extern "C" fn(),
    #[cfg(target_os = "macos")]
    history: unsafe extern "C" fn(i32, i32),
    event_clock: Option<unsafe extern "C" fn() -> u32>,
    clipboard: Option<ClipboardFunctions>,
    #[cfg(target_os = "macos")]
    surface_state: Option<unsafe extern "C" fn(*mut f64)>,
}

impl Window {
    pub fn open(path: &Path, size: [u32; 2], measure: bool, chrome: bool) -> Result<Self> {
        let library = Library::open(path)?;
        // SAFETY: these signatures are the window bridge's ABI. The library
        // stays open while its handles and function pointers are in use.
        macro_rules! function {
            ($name:literal, $signature:ty) => {{
                let address = library.symbol($name)?;
                unsafe { std::mem::transmute::<*mut c_void, $signature>(address.as_ptr()) }
            }};
        }
        let event_size = function!(c"ng_event_size", unsafe extern "C" fn() -> u32);
        if usize::try_from(unsafe { event_size() })? != std::mem::size_of::<Event>() {
            return Err("unsupported native window event ABI".into());
        }

        let create = function!(c"ng_create", unsafe extern "C" fn(u32, u32) -> *mut c_void);
        let set_title = function!(c"ng_set_title", unsafe extern "C" fn(*const c_char));
        let pump = function!(c"ng_pump", unsafe extern "C" fn());
        let next = function!(c"ng_next_event", unsafe extern "C" fn(*mut Event) -> i32);
        let wait = function!(c"ng_wait_event", unsafe extern "C" fn(f64) -> i32);
        let show = function!(c"ng_show_after_surface", unsafe extern "C" fn());
        let hide = function!(c"ng_hide", unsafe extern "C" fn());
        #[cfg(target_os = "macos")]
        let history = function!(c"ng_set_history", unsafe extern "C" fn(i32, i32));
        let event_clock = if measure {
            Some(function!(c"ng_event_clock", unsafe extern "C" fn() -> u32))
        } else {
            None
        };
        #[cfg(target_os = "linux")]
        let surface_system = function!(c"ng_surface_system", unsafe extern "C" fn() -> i32);
        #[cfg(target_os = "linux")]
        let window_handle = function!(c"ng_window_handle", unsafe extern "C" fn() -> *mut c_void);

        let clipboard = if chrome {
            Some(ClipboardFunctions {
                copy: function!(c"ng_clipboard_copy", unsafe extern "C" fn() -> *mut c_char),
                write: function!(
                    c"ng_clipboard_write",
                    unsafe extern "C" fn(*const c_char) -> i32
                ),
                free: function!(c"ng_free", unsafe extern "C" fn(*mut c_void)),
            })
        } else {
            None
        };
        #[cfg(target_os = "macos")]
        let surface_state = if chrome {
            Some(function!(
                c"ng_surface_state",
                unsafe extern "C" fn(*mut f64)
            ))
        } else {
            None
        };

        // SAFETY: called from main. Both bridges require their main thread and
        // return null if a native window could not be created.
        let handle = NonNull::new(unsafe { create(size[0], size[1]) })
            .ok_or("could not open the native window")?;
        unsafe { set_title(c"Foafnaut".as_ptr()) };

        #[cfg(target_os = "macos")]
        let (display, window) = (
            raw_window_handle::AppKitDisplayHandle::new().into(),
            raw_window_handle::AppKitWindowHandle::new(handle).into(),
        );
        #[cfg(target_os = "linux")]
        let (display, window) = {
            let window =
                NonNull::new(unsafe { window_handle() }).ok_or("missing Linux window handle")?;
            match unsafe { surface_system() } {
                1 => (
                    raw_window_handle::XlibDisplayHandle::new(Some(handle), 0).into(),
                    raw_window_handle::XlibWindowHandle::new(window.as_ptr() as libc::c_ulong)
                        .into(),
                ),
                2 => (
                    raw_window_handle::WaylandDisplayHandle::new(handle).into(),
                    raw_window_handle::WaylandWindowHandle::new(window).into(),
                ),
                _ => return Err("unsupported Linux window system".into()),
            }
        };

        Ok(Self {
            _library: library,
            display,
            window,
            pump,
            next,
            wait,
            show,
            hide,
            #[cfg(target_os = "macos")]
            history,
            event_clock,
            clipboard,
            #[cfg(target_os = "macos")]
            surface_state,
        })
    }

    pub fn surface(&self, instance: &wgpu::Instance) -> Result<wgpu::Surface<'_>> {
        // SAFETY: the existing bridges retain the native handles. The surface
        // borrows this Window and is dropped before the window is hidden.
        let surface = unsafe {
            instance.create_surface_unsafe(wgpu::SurfaceTargetUnsafe::RawHandle {
                raw_display_handle: Some(self.display),
                raw_window_handle: self.window,
            })
        }?;
        Ok(surface)
    }

    pub fn show(&self) {
        // SAFETY: all window calls are made on main while the library is live.
        unsafe { (self.show)() };
    }

    pub fn set_history(&self, back: bool, forward: bool) {
        #[cfg(target_os = "macos")]
        // SAFETY: this is a main-thread call while the AppKit bridge is loaded.
        unsafe {
            (self.history)(back.into(), forward.into())
        };
        #[cfg(target_os = "linux")]
        let _ = (back, forward);
    }

    pub fn shell_scale(&self) -> u32 {
        #[cfg(target_os = "macos")]
        if let Some(surface_state) = self.surface_state {
            // SAFETY: the bridge writes 18 doubles on the main thread.
            let mut state = [0.0; 18];
            unsafe { surface_state(state.as_mut_ptr()) };
            return (state[9].round() as u32).max(1);
        }
        1
    }

    pub fn wait_and_pump(&self, max_wait: Duration) {
        // SAFETY: all window calls are made on main while the library is live.
        unsafe {
            (self.wait)(max_wait.as_secs_f64() * 1000.0);
            (self.pump)();
        }
    }

    pub fn event_time(&self) -> Option<u32> {
        // SAFETY: the function belongs to the live bridge and is called on main.
        self.event_clock.map(|clock| unsafe { clock() })
    }

    pub fn next(&self) -> Option<Event> {
        let mut event = Event::default();
        // SAFETY: the bridge's event size was checked at construction.
        (unsafe { (self.next)(&mut event) } == 1).then_some(event)
    }
}

impl Clipboard for Window {
    fn read(&self) -> String {
        let Some(clipboard) = &self.clipboard else {
            return String::new();
        };
        // SAFETY: on main, the live bridge allocates a nul-terminated snapshot.
        // Free it through the same bridge once the text has been copied.
        unsafe {
            let pointer = (clipboard.copy)();
            if pointer.is_null() {
                return String::new();
            }
            let text = CStr::from_ptr(pointer).to_string_lossy().into_owned();
            (clipboard.free)(pointer.cast());
            text
        }
    }

    fn write(&self, text: &str) {
        if let Some(clipboard) = &self.clipboard
            && let Ok(text) = CString::new(text)
        {
            // SAFETY: on main, the live bridge copies the supplied UTF-8 during the call.
            unsafe { (clipboard.write)(text.as_ptr()) };
        }
    }
}

impl Drop for Window {
    fn drop(&mut self) {
        // SAFETY: the borrowed surface has been dropped and the library is live.
        unsafe { (self.hide)() };
    }
}
