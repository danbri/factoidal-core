use std::borrow::Cow;
use std::ffi::{CStr, CString, c_char, c_void};
use std::path::{Path, PathBuf};
use std::ptr::NonNull;
use std::time::Duration;
#[cfg(target_os = "macos")]
use std::{ffi::OsStr, os::unix::ffi::OsStrExt};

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

#[cfg(target_os = "macos")]
type PopupMenu = unsafe extern "C" fn(i32, i32, *const *const c_char, u32) -> i32;

struct AccessibilityFunctions {
    wanted: unsafe extern "C" fn() -> i32,
    tree: unsafe extern "C" fn(*const c_char) -> i32,
    view: unsafe extern "C" fn(f64, f64),
    announce: unsafe extern "C" fn(*const c_char, i32),
}

pub struct Window {
    library: Library,
    display: RawDisplayHandle,
    window: RawWindowHandle,
    pump: unsafe extern "C" fn(),
    next: unsafe extern "C" fn(*mut Event) -> i32,
    wait: unsafe extern "C" fn(f64) -> i32,
    show: unsafe extern "C" fn(),
    title: unsafe extern "C" fn(*const c_char),
    cursor: unsafe extern "C" fn(i32),
    shown_cursor: std::cell::Cell<i32>,
    hide: unsafe extern "C" fn(),
    #[cfg(target_os = "macos")]
    history: unsafe extern "C" fn(i32, i32),
    event_clock: Option<unsafe extern "C" fn() -> u32>,
    clipboard: Option<ClipboardFunctions>,
    accessibility: Option<AccessibilityFunctions>,
    #[cfg(target_os = "macos")]
    file_panel: Option<unsafe extern "C" fn() -> *mut c_char>,
    #[cfg(target_os = "macos")]
    popup_menu: Option<PopupMenu>,
    surface_state: unsafe extern "C" fn(*mut f64),
}

impl Window {
    #[cfg(target_os = "macos")]
    pub(crate) fn print_library(&self) -> &Library {
        &self.library
    }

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
        let set_cursor = function!(c"ng_set_cursor", unsafe extern "C" fn(i32));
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
        let file_panel = if chrome {
            Some(function!(
                c"ng_open_file_panel",
                unsafe extern "C" fn() -> *mut c_char
            ))
        } else {
            None
        };
        #[cfg(target_os = "macos")]
        let popup_menu = if chrome {
            library.symbol(c"ng_popup_menu").ok().map(|address| {
                // SAFETY: this is the AppKit bridge's optional popup ABI.
                unsafe { std::mem::transmute::<*mut c_void, PopupMenu>(address.as_ptr()) }
            })
        } else {
            None
        };
        let surface_state = function!(c"ng_surface_state", unsafe extern "C" fn(*mut f64));
        let accessibility = (|| -> Result<_> {
            Ok(AccessibilityFunctions {
                wanted: function!(c"ng_ax_wanted", unsafe extern "C" fn() -> i32),
                tree: function!(
                    c"ng_ax_set_tree",
                    unsafe extern "C" fn(*const c_char) -> i32
                ),
                view: function!(c"ng_ax_set_view", unsafe extern "C" fn(f64, f64)),
                announce: function!(c"ng_ax_announce", unsafe extern "C" fn(*const c_char, i32)),
            })
        })()
        .ok();

        // SAFETY: called from main. Both bridges require their main thread and
        // return null if a native window could not be created.
        let handle = if cfg!(target_os = "macos") && chrome {
            let create_browser =
                function!(c"ng_create_browser", unsafe extern "C" fn() -> *mut c_void);
            unsafe { create_browser() }
        } else {
            unsafe { create(size[0], size[1]) }
        };
        let handle = NonNull::new(handle).ok_or("could not open the native window")?;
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
            library,
            display,
            window,
            pump,
            next,
            wait,
            show,
            title: set_title,
            cursor: set_cursor,
            shown_cursor: std::cell::Cell::new(0),
            hide,
            #[cfg(target_os = "macos")]
            history,
            event_clock,
            clipboard,
            accessibility,
            #[cfg(target_os = "macos")]
            file_panel,
            #[cfg(target_os = "macos")]
            popup_menu,
            surface_state,
        })
    }

    pub fn accessibility_available(&self) -> bool {
        self.accessibility.is_some()
    }

    pub fn accessibility_wanted(&self) -> bool {
        // SAFETY: the bridge lives alongside this main-thread window.
        self.accessibility
            .as_ref()
            .is_some_and(|ax| unsafe { (ax.wanted)() != 0 })
    }

    pub fn accessibility_tree(&self, tree: &serde_json::Value) -> Result<()> {
        let ax = self
            .accessibility
            .as_ref()
            .ok_or("accessibility bridge unavailable")?;
        let text = CString::new(serde_json::to_vec(tree)?)?;
        // SAFETY: the bridge reads the terminated JSON during the main-thread call.
        if unsafe { (ax.tree)(text.as_ptr()) } < 0 {
            return Err("the window refused the engine accessibility tree".into());
        }
        Ok(())
    }

    pub fn accessibility_view(&self, top: f64, scroll: f64) {
        if let Some(ax) = &self.accessibility {
            // SAFETY: the bridge lives alongside this main-thread window.
            unsafe { (ax.view)(top, scroll) };
        }
    }

    pub fn accessibility_announce(&self, text: &str, assertive: bool) {
        if let Some(ax) = &self.accessibility
            && let Ok(text) = CString::new(text)
        {
            // SAFETY: the bridge reads the terminated text during the main-thread call.
            unsafe { (ax.announce)(text.as_ptr(), assertive.into()) };
        }
    }

    #[cfg(target_os = "macos")]
    pub fn choose_file(&self) -> Option<PathBuf> {
        let chooser = self.file_panel?;
        let free = self.clipboard.as_ref()?.free;
        // SAFETY: the bridge is retained, and the main-thread picker returns
        // either null or an owned C path from the same allocator as ng_free.
        let pointer = NonNull::new(unsafe { chooser() })?;
        let path = PathBuf::from(OsStr::from_bytes(
            unsafe { CStr::from_ptr(pointer.as_ptr()) }.to_bytes(),
        ));
        unsafe { free(pointer.as_ptr().cast()) };
        Some(path)
    }

    #[cfg(target_os = "macos")]
    pub fn choose_save_file(&self, name: &str) -> Option<PathBuf> {
        let name = CString::new(name).ok()?;
        let free = self.clipboard.as_ref()?.free;
        let symbol = self.library.symbol(c"ng_save_file_panel").ok()?;
        // SAFETY: AppKit receives the suggestion during this main-thread call and
        // returns null or its owned filesystem path, to be released by ng_free.
        unsafe {
            let choose = std::mem::transmute::<
                *mut c_void,
                unsafe extern "C" fn(*const c_char) -> *mut c_char,
            >(symbol.as_ptr());
            let pointer = NonNull::new(choose(name.as_ptr()))?;
            let path = PathBuf::from(OsStr::from_bytes(
                CStr::from_ptr(pointer.as_ptr()).to_bytes(),
            ));
            free(pointer.as_ptr().cast());
            Some(path)
        }
    }

    #[cfg(target_os = "linux")]
    pub fn choose_save_file(&self, _name: &str) -> Option<PathBuf> {
        None
    }

    #[cfg(target_os = "linux")]
    pub fn choose_file(&self) -> Option<PathBuf> {
        None
    }

    pub fn supports_popup_menu(&self) -> bool {
        #[cfg(target_os = "macos")]
        {
            self.popup_menu.is_some()
        }
        #[cfg(target_os = "linux")]
        {
            false
        }
    }

    #[cfg(target_os = "macos")]
    pub fn popup_menu(&self, at: &Event, labels: &[&str]) -> Option<usize> {
        let popup = self.popup_menu?;
        let labels: Vec<CString> = labels
            .iter()
            .map(|label| CString::new(*label))
            .collect::<std::result::Result<_, _>>()
            .ok()?;
        let pointers: Vec<*const c_char> = labels.iter().map(|label| label.as_ptr()).collect();
        let count = u32::try_from(pointers.len()).ok()?;
        // SAFETY: on main, the bridge reads this array and copies each label before
        // displaying the menu. The strings remain alive until it returns.
        usize::try_from(unsafe { popup(at.a, at.b, pointers.as_ptr(), count) }).ok()
    }

    #[cfg(target_os = "linux")]
    pub fn popup_menu(&self, _at: &Event, _labels: &[&str]) -> Option<usize> {
        None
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

    pub fn set_title(&self, title: &str) {
        let title = native_title(title);
        // SAFETY: the bridge copies the live, NUL-terminated string on the main thread.
        unsafe { (self.title)(title.as_ptr()) };
    }

    pub fn set_cursor(&self, code: i32) {
        if self.shown_cursor.replace(code) != code {
            // SAFETY: the platform cursor bridge is called on the window thread.
            unsafe { (self.cursor)(code) };
        }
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

    pub fn reduced_motion(&self) -> bool {
        #[cfg(target_os = "macos")]
        {
            let Ok(address) = self.library.symbol(c"ng_reduce_motion") else {
                return false;
            };
            // SAFETY: the live AppKit bridge supplies this ABI on the main thread.
            let preference = unsafe {
                std::mem::transmute::<*mut c_void, unsafe extern "C" fn() -> i32>(address.as_ptr())
            };
            unsafe { preference() != 0 }
        }
        #[cfg(target_os = "linux")]
        false
    }

    #[cfg(target_os = "macos")]
    pub fn preferred_language(&self) -> Option<String> {
        let address = self.library.symbol(c"ng_copy_preferred_language").ok()?;
        // SAFETY: AppKit copies at most the given capacity on the calling main thread.
        // The loaded library and the byte buffer remain live throughout the call.
        let copy = unsafe {
            std::mem::transmute::<*mut c_void, unsafe extern "C" fn(*mut u8, usize) -> usize>(
                address.as_ptr(),
            )
        };
        let mut bytes = [0; 128];
        let size = unsafe { copy(bytes.as_mut_ptr(), bytes.len()) };
        let tag = std::str::from_utf8(bytes.get(..size)?).ok()?;
        (!tag.is_empty()).then(|| tag.to_owned())
    }

    fn surface_status(&self) -> [f64; 18] {
        // SAFETY: the bridge writes 18 doubles on the main thread.
        let mut state = [0.0; 18];
        unsafe { (self.surface_state)(state.as_mut_ptr()) };
        state
    }

    pub fn backing_scale(&self) -> u32 {
        (self.surface_status()[9].round() as u32).max(1)
    }

    pub fn can_present(&self) -> bool {
        self.surface_status()[15] != 0.0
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

    pub fn open_external(&self, url: &str) -> bool {
        let (Ok(symbol), Ok(url)) = (self.library.symbol(c"ng_open_external"), CString::new(url))
        else {
            return false;
        };
        // SAFETY: the window library's ABI takes a null-terminated UTF-8 URL and
        // completes before the CString and library are dropped.
        unsafe {
            let open = std::mem::transmute::<*mut c_void, unsafe extern "C" fn(*const c_char) -> i32>(
                symbol.as_ptr(),
            );
            open(url.as_ptr()) != 0
        }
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

fn native_title(title: &str) -> Cow<'static, CStr> {
    if title.is_empty() {
        return Cow::Borrowed(c"Foafnaut");
    }
    CString::new(title).map_or(Cow::Borrowed(c"Foafnaut"), Cow::Owned)
}

#[cfg(test)]
mod tests {
    use super::native_title;

    #[test]
    fn native_title_carries_utf8_and_handles_empty_or_invalid_text() {
        let title = "Foaf — Ελληνικά";
        assert_eq!(native_title(title).to_bytes(), title.as_bytes());
        assert_eq!(native_title("").as_ref(), c"Foafnaut");
        assert_eq!(native_title("broken\0title").as_ref(), c"Foafnaut");
    }
}
