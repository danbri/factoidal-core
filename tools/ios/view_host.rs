// iOS platform glue for the existing BubblePopKit document session ABI.
use std::ffi::{CStr, c_char, c_void};
use std::time::Instant;

unsafe extern "C" {
    fn web_session_new() -> *mut c_void;
    fn web_session_free(session: *mut c_void);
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
unsafe extern "C" fn bpk_view_frame(
    view: &ViewHost,
    html: *const c_char,
    width: u32,
    height: u32,
    length: *mut u32,
) -> *mut u8 {
    let elapsed = view
        .first_presentation
        .map_or(0, |start| start.elapsed().as_millis());
    let time = u64::try_from(elapsed).unwrap_or(u64::MAX);
    let request = format!("{{\"cpu\":true,\"nativeAnimation\":true,\"animationTime\":{time}}}\0");
    let request = CStr::from_bytes_with_nul(request.as_bytes()).expect("numeric frame request");
    unsafe { web_session_call_bin(view.session, html, request.as_ptr(), width, height, length) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_destroy(view: *mut ViewHost) {
    if !view.is_null() {
        let view = unsafe { Box::from_raw(view) };
        unsafe { web_session_free(view.session) };
    }
}
