// iOS platform glue for the existing BubblePopKit document session ABI.
use std::ffi::{c_char, c_void};
use std::time::Instant;

unsafe extern "C" {
    fn web_session_new() -> *mut c_void;
    fn web_session_free(session: *mut c_void);
    fn web_session_call(
        session: *mut c_void,
        html: *const c_char,
        request: *const c_char,
        width: u32,
        height: u32,
    ) -> *mut c_char;
    fn web_session_call_bin(
        session: *mut c_void,
        html: *const c_char,
        request: *const c_char,
        width: u32,
        height: u32,
        length: *mut u32,
    ) -> *mut u8;
}

pub struct ViewHost {
    session: *mut c_void,
    first_presentation: Option<Instant>,
}

#[unsafe(no_mangle)]
extern "C" fn bpk_view_create() -> *mut ViewHost {
    let session = unsafe { web_session_new() };
    if session.is_null() {
        return std::ptr::null_mut();
    }
    Box::into_raw(Box::new(ViewHost {
        session,
        first_presentation: None,
    }))
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_presented(view: &mut ViewHost) {
    view.first_presentation.get_or_insert_with(Instant::now);
}

#[unsafe(no_mangle)]
extern "C" fn bpk_view_elapsed(view: &ViewHost) -> u64 {
    let elapsed = view
        .first_presentation
        .map_or(0, |start| start.elapsed().as_millis());
    u64::try_from(elapsed).unwrap_or(u64::MAX)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_query(
    view: &ViewHost,
    html: *const c_char,
    request: *const c_char,
    width: u32,
    height: u32,
) -> *mut c_char {
    unsafe { web_session_call(view.session, html, request, width, height) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_frame(
    view: &ViewHost,
    html: *const c_char,
    request: *const c_char,
    width: u32,
    height: u32,
    length: *mut u32,
) -> *mut u8 {
    unsafe { web_session_call_bin(view.session, html, request, width, height, length) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_destroy(view: *mut ViewHost) {
    if !view.is_null() {
        let view = unsafe { Box::from_raw(view) };
        unsafe { web_session_free(view.session) };
    }
}
