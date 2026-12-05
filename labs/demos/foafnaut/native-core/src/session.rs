//! Ownership of the platform-independent `web_session_*` C ABI.

use std::ffi::{CStr, CString, c_char, c_void};
use std::mem::ManuallyDrop;
use std::ptr::NonNull;
use std::sync::Arc;

use serde_json::Value;

use crate::Result;

pub type NewSession = unsafe extern "C" fn() -> *mut c_void;
pub type FreeSession = unsafe extern "C" fn(*mut c_void);
pub type Call =
    unsafe extern "C" fn(*mut c_void, *const c_char, *const c_char, u32, u32) -> *mut c_char;
pub type CallBin =
    unsafe extern "C" fn(*mut c_void, *const c_char, *const c_char, u32, u32, *mut u32) -> *mut u8;
pub type FreeAnswer = unsafe extern "C" fn(*mut c_void);

/// Identity of one owned session lifetime, independent of its native address.
/// Outstanding owners/tickets retain this allocation, so its identity cannot
/// collide with a later session even when the engine reuses its raw handle.
#[derive(Clone, Debug)]
pub struct SessionId(Arc<()>);

impl SessionId {
    /// Mint one token when a host creates an owned engine session. Native and
    /// Rust/Wasm adapters retain that token and clone it for every operation
    /// until the session is destroyed; a replacement must mint a fresh token.
    /// This is I/O lifetime identity, not authority to access a native handle.
    pub fn new() -> Self {
        Self(Arc::new(()))
    }
}

impl Default for SessionId {
    fn default() -> Self {
        Self::new()
    }
}

impl PartialEq for SessionId {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for SessionId {}

/// One engine's session ABI, supplied by static linkage or a platform loader.
/// Sessions and their answers borrow the table, so the platform must retain the
/// loaded engine for at least as long as this table exists.
pub struct SessionApi {
    new_session: NewSession,
    free_session: FreeSession,
    call: Call,
    call_bin: CallBin,
    free_answer: FreeAnswer,
}

impl SessionApi {
    /// Construct a table from the engine's matching C exports.
    ///
    /// # Safety
    /// Every function must implement the `web_render_shim.c` signature and
    /// allocation contract. A successful call returns an owned allocation:
    /// JSON is NUL-terminated, and binary has the reported readable length.
    /// `free_answer` releases either allocation exactly once. The functions
    /// must remain executable for the table's lifetime, and any engine runtime
    /// initialisation required by the target must precede `session()`.
    pub const unsafe fn new(
        new_session: NewSession,
        free_session: FreeSession,
        call: Call,
        call_bin: CallBin,
        free_answer: FreeAnswer,
    ) -> Self {
        Self {
            new_session,
            free_session,
            call,
            call_bin,
            free_answer,
        }
    }

    pub fn session(&self) -> Result<Session<'_>> {
        // SAFETY: the table's constructor requires the matching live engine ABI.
        let handle = NonNull::new(unsafe { (self.new_session)() })
            .ok_or("the native engine could not create a session")?;
        Ok(Session {
            api: self,
            handle,
            id: SessionId::new(),
        })
    }

    /// Take ownership of a text answer from another export of the same engine.
    ///
    /// # Safety
    /// `pointer` must be null or an owned NUL-terminated allocation belonging to
    /// this table's `free_answer`. The caller transfers its sole ownership.
    pub unsafe fn text_answer(&self, pointer: *mut c_char) -> Result<TextAnswer<'_>> {
        let pointer = NonNull::new(pointer).ok_or("the native engine returned no answer")?;
        Ok(TextAnswer {
            answer: OwnedAnswer {
                pointer: pointer.cast(),
                api: self,
            },
        })
    }

    /// Decode and free an owned text answer, including malformed and error replies.
    ///
    /// # Safety
    /// The pointer has the ownership and termination requirements of `text_answer`.
    pub unsafe fn read_answer(&self, pointer: *mut c_char) -> Result<Value> {
        // SAFETY: this method forwards its caller's ownership contract unchanged.
        unsafe { self.text_answer(pointer) }?.json()
    }
}

/// A single owned engine session. Calls require an exclusive borrow. The opaque
/// native handle is neither Send nor Sync; platform event loops must not issue
/// concurrent operations against it.
pub struct Session<'api> {
    api: &'api SessionApi,
    handle: NonNull<c_void>,
    id: SessionId,
}

impl<'api> Session<'api> {
    /// A cloneable identity token, not permission to call the native handle.
    pub fn id(&self) -> SessionId {
        self.id.clone()
    }

    /// Borrow the handle for an additional export of the same engine. This does
    /// not transfer ownership. Such calls must finish before the session ends
    /// and must honour the engine's exclusive-access contract.
    pub fn handle(&self) -> NonNull<c_void> {
        self.handle
    }

    pub fn call(&mut self, html: &str, request: &Value, size: [u32; 2]) -> Result<Value> {
        let html = CString::new(html)?;
        let request = CString::new(serde_json::to_vec(request)?)?;
        self.call_cstr(&html, &request, size)
    }

    pub fn call_cstr(&mut self, html: &CStr, request: &CStr, size: [u32; 2]) -> Result<Value> {
        self.text_answer(html, request, size)?.json()
    }

    /// An owned JSON-text reply for adapters whose surrounding C interface
    /// consumes text. Its allocation is independent of the session after the
    /// call, but retains the engine table until released or transferred.
    pub fn text_answer(
        &mut self,
        html: &CStr,
        request: &CStr,
        size: [u32; 2],
    ) -> Result<TextAnswer<'api>> {
        // SAFETY: the session is live and exclusively borrowed; strings remain
        // terminated and live for the duration of the engine call.
        let pointer = unsafe {
            (self.api.call)(
                self.handle.as_ptr(),
                html.as_ptr(),
                request.as_ptr(),
                size[0],
                size[1],
            )
        };
        // SAFETY: a matching call returns the owned text allocation required here.
        unsafe { self.api.text_answer(pointer) }
    }

    /// Decode or upload borrowed packet bytes while the answer guard owns them.
    /// The callback cannot return a borrow into the released allocation.
    pub fn with_frame<T>(
        &mut self,
        html: &str,
        request: &Value,
        size: [u32; 2],
        consume: impl FnOnce(&[u8]) -> Result<T>,
    ) -> Result<T> {
        let html = CString::new(html)?;
        let request = CString::new(serde_json::to_vec(request)?)?;
        self.with_frame_cstr(&html, &request, size, consume)
    }

    pub fn with_frame_cstr<T>(
        &mut self,
        html: &CStr,
        request: &CStr,
        size: [u32; 2],
        consume: impl FnOnce(&[u8]) -> Result<T>,
    ) -> Result<T> {
        let answer = self.frame_answer(html, request, size)?;
        consume(answer.as_bytes())
    }

    /// Own a binary reply independently of the session. This lets a platform
    /// record engine time separately from decoding and presentation without
    /// copying the complete packet or relinquishing its allocation guard.
    pub fn frame_answer(
        &mut self,
        html: &CStr,
        request: &CStr,
        size: [u32; 2],
    ) -> Result<FrameAnswer<'api>> {
        let mut length = 0u32;
        // SAFETY: the session is exclusively borrowed and all arguments are live.
        let pointer = unsafe {
            (self.api.call_bin)(
                self.handle.as_ptr(),
                html.as_ptr(),
                request.as_ptr(),
                size[0],
                size[1],
                &mut length,
            )
        };
        let answer = OwnedAnswer {
            pointer: NonNull::new(pointer).ok_or("the native engine returned no frame packet")?,
            api: self.api,
        };
        // Keep the guard before any fallible conversion so every allocation is
        // released even on a target whose pointer range cannot hold the reply.
        let length = usize::try_from(length)?;
        if length > isize::MAX as usize {
            return Err("native frame answer exceeds the slice size limit".into());
        }
        Ok(FrameAnswer { answer, length })
    }
}

impl Drop for Session<'_> {
    fn drop(&mut self) {
        // SAFETY: this is the sole session owner and its engine table is live.
        unsafe { (self.api.free_session)(self.handle.as_ptr()) };
    }
}

struct OwnedAnswer<'api> {
    pointer: NonNull<u8>,
    api: &'api SessionApi,
}

impl Drop for OwnedAnswer<'_> {
    fn drop(&mut self) {
        // SAFETY: a matching engine call transferred this allocation exactly once.
        unsafe { (self.api.free_answer)(self.pointer.as_ptr().cast()) };
    }
}

pub struct TextAnswer<'api> {
    answer: OwnedAnswer<'api>,
}

impl TextAnswer<'_> {
    pub fn as_c_str(&self) -> &CStr {
        // SAFETY: only the matching text-call path can construct this guard, and
        // its ABI promises a NUL terminator within the owned allocation.
        unsafe { CStr::from_ptr(self.answer.pointer.as_ptr().cast()) }
    }

    pub fn json(&self) -> Result<Value> {
        let value: Value = serde_json::from_slice(self.as_c_str().to_bytes())?;
        if let Some(message) = value["error"].as_str() {
            return Err(message.to_owned().into());
        }
        Ok(value)
    }

    /// Transfer the allocation to an existing C consumer. That consumer must
    /// keep the engine loaded and call its `web_render_free` exactly once.
    pub fn into_raw(self) -> *mut c_char {
        let answer = ManuallyDrop::new(self);
        answer.answer.pointer.as_ptr().cast()
    }
}

pub struct FrameAnswer<'api> {
    answer: OwnedAnswer<'api>,
    length: usize,
}

impl FrameAnswer<'_> {
    pub fn as_bytes(&self) -> &[u8] {
        // SAFETY: the matching ABI reports the readable allocation size, checked
        // against Rust's slice limit on construction; the guard retains ownership.
        unsafe { std::slice::from_raw_parts(self.answer.pointer.as_ptr(), self.length) }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use serde_json::json;

    use super::*;

    #[derive(Default)]
    struct Counts {
        calls: AtomicUsize,
        answers_freed: AtomicUsize,
        sessions_freed: AtomicUsize,
    }

    struct FakeSession(Arc<Counts>);

    #[repr(C)]
    struct FakeAnswer {
        counts: Arc<Counts>,
        bytes: [u8; 256],
    }

    unsafe extern "C" fn new_session() -> *mut c_void {
        Box::into_raw(Box::new(FakeSession(Arc::new(Counts::default())))).cast()
    }

    unsafe extern "C" fn free_session(pointer: *mut c_void) {
        // SAFETY: new_session creates this allocation and Session owns it once.
        let session = unsafe { Box::from_raw(pointer.cast::<FakeSession>()) };
        session.0.sessions_freed.fetch_add(1, Ordering::SeqCst);
    }

    fn allocate(bytes: &[u8], counts: &Arc<Counts>) -> *mut u8 {
        let mut answer = Box::new(FakeAnswer {
            counts: counts.clone(),
            bytes: [0; 256],
        });
        answer.bytes[..bytes.len()].copy_from_slice(bytes);
        // The fixed test storage leaves a zero byte after each JSON reply.
        let answer = Box::into_raw(answer);
        // SAFETY: answer is a live allocation and addr_of_mut creates no borrow.
        unsafe { std::ptr::addr_of_mut!((*answer).bytes).cast() }
    }

    unsafe extern "C" fn free_answer(pointer: *mut c_void) {
        // SAFETY: allocate returns exactly the address of this field of FakeAnswer.
        let pointer = unsafe {
            pointer
                .cast::<u8>()
                .sub(std::mem::offset_of!(FakeAnswer, bytes))
                .cast::<FakeAnswer>()
        };
        // SAFETY: the answer guard owns this allocation once.
        let answer = unsafe { Box::from_raw(pointer) };
        answer.counts.answers_freed.fetch_add(1, Ordering::SeqCst);
    }

    unsafe extern "C" fn call(
        session: *mut c_void,
        _html: *const c_char,
        request: *const c_char,
        _width: u32,
        _height: u32,
    ) -> *mut c_char {
        // SAFETY: the session and terminated request belong to the active call.
        let (session, request) = unsafe {
            (
                &*session.cast::<FakeSession>(),
                CStr::from_ptr(request).to_bytes(),
            )
        };
        session.0.calls.fetch_add(1, Ordering::SeqCst);
        let bytes = match request {
            b"null-reply" => return std::ptr::null_mut(),
            b"malformed" => b"{broken".as_slice(),
            b"refused" => br#"{"error":"engine refused the request"}"#.as_slice(),
            value => value,
        };
        allocate(bytes, &session.0).cast()
    }

    unsafe extern "C" fn call_bin(
        session: *mut c_void,
        _html: *const c_char,
        request: *const c_char,
        _width: u32,
        _height: u32,
        length: *mut u32,
    ) -> *mut u8 {
        // SAFETY: the active call owns its session, request and writable length.
        let (session, request) = unsafe {
            (
                &*session.cast::<FakeSession>(),
                CStr::from_ptr(request).to_bytes(),
            )
        };
        session.0.calls.fetch_add(1, Ordering::SeqCst);
        if request == b"null-reply" {
            return std::ptr::null_mut();
        }
        let packet = [
            24, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, b'{', b'}', b' ', b' ', 42, 0, 0, 0,
        ];
        // SAFETY: length is a valid out parameter supplied by frame_answer.
        unsafe { *length = packet.len() as u32 };
        allocate(&packet, &session.0)
    }

    // SAFETY: all five functions above implement this test allocation's ABI.
    static API: SessionApi =
        unsafe { SessionApi::new(new_session, free_session, call, call_bin, free_answer) };

    thread_local! {
        static POOLED_SESSION: FakeSession = FakeSession(Arc::new(Counts::default()));
    }

    unsafe extern "C" fn pooled_session() -> *mut c_void {
        POOLED_SESSION.with(|session| std::ptr::from_ref(session).cast_mut().cast())
    }

    unsafe extern "C" fn release_pooled_session(_pointer: *mut c_void) {}

    #[test]
    fn reused_native_handle_cannot_accept_a_retained_transfer_reply() -> Result<()> {
        use crate::loading::{NetworkSession, TransferJob, TransferStep};
        use crate::query::EngineQuery;

        struct Network<'a> {
            session: Session<'a>,
            queries: usize,
        }
        impl EngineQuery for Network<'_> {
            fn call(&mut self, _html: &str, _request: &Value, _size: [u32; 2]) -> Result<Value> {
                self.queries += 1;
                Ok(json!({}))
            }
        }
        impl NetworkSession for Network<'_> {
            fn session_id(&self) -> SessionId {
                self.session.id()
            }
            fn call_network(&mut self, _request: Value) -> Result<Value> {
                self.queries += 1;
                Ok(json!({"id":1,"wire":{"id":1,"url":"https://example.test/"}}))
            }
        }

        // SAFETY: pooled_session lends one live test record to each sequential
        // logical session. Its release returns the handle to that pool; the
        // normal test calls/answers use the same FakeSession ABI and storage.
        let api = unsafe {
            SessionApi::new(
                pooled_session,
                release_pooled_session,
                call,
                call_bin,
                free_answer,
            )
        };
        let mut first = Network {
            session: api.session()?,
            queries: 0,
        };
        let handle = first.session.handle();
        let retained = first.session.id();
        let mut job = TransferJob::start(&mut first, 7, "navigation", json!({}), 8)?;
        let TransferStep::Wire(ticket) = job.next(&mut first, 7, true)? else {
            return Err("expected a pending first-session ticket".into());
        };
        let reply = ticket.reply(json!({"status":200}), vec![42]);
        drop(first);
        let mut second = Network {
            session: api.session()?,
            queries: 0,
        };
        assert_eq!(
            second.session.handle(),
            handle,
            "the fixture must reuse its native address"
        );
        assert_ne!(retained, second.session.id());
        assert!(job.answer(&mut second, 7, reply).is_err());
        assert!(job.next(&mut second, 7, true).is_err());
        assert!(job.cancel(&mut second, 7).is_err());
        assert_eq!(
            second.queries, 0,
            "a reused handle reached the new session/cookie envelope"
        );
        Ok(())
    }

    fn counts(session: &Session<'_>) -> Arc<Counts> {
        // SAFETY: the session was made by this test's new_session function.
        unsafe { &*session.handle().as_ptr().cast::<FakeSession>() }
            .0
            .clone()
    }

    #[test]
    fn session_and_json_answers_are_released_once() -> Result<()> {
        let mut session = API.session()?;
        let counts = counts(&session);
        assert_eq!(
            session.call("<p>page</p>", &json!({"op":"inspect"}), [100, 80])?,
            json!({"op":"inspect"})
        );
        assert_eq!(counts.answers_freed.load(Ordering::SeqCst), 1);
        assert!(session.call_cstr(c"", c"malformed", [1, 1]).is_err());
        assert_eq!(counts.answers_freed.load(Ordering::SeqCst), 2);
        assert_eq!(
            session
                .call_cstr(c"", c"refused", [1, 1])
                .err()
                .unwrap()
                .to_string(),
            "engine refused the request"
        );
        assert_eq!(counts.answers_freed.load(Ordering::SeqCst), 3);
        assert!(session.call_cstr(c"", c"null-reply", [1, 1]).is_err());
        assert_eq!(counts.answers_freed.load(Ordering::SeqCst), 3);
        drop(session);
        assert_eq!(counts.sessions_freed.load(Ordering::SeqCst), 1);
        Ok(())
    }

    #[test]
    fn binary_answer_is_released_on_success_refusal_and_unwind() -> Result<()> {
        let mut session = API.session()?;
        let counts = counts(&session);
        session.with_frame("", &json!({"op":"render"}), [1, 1], |packet| {
            let (head, sections) = crate::frame_packet::decode_packet(packet)?;
            assert_eq!(head, json!({}));
            assert_eq!(sections[0], [42]);
            assert_eq!(counts.answers_freed.load(Ordering::SeqCst), 0);
            Ok(())
        })?;
        assert_eq!(counts.answers_freed.load(Ordering::SeqCst), 1);
        let error = session.with_frame("", &json!({}), [1, 1], |_| -> Result<()> {
            Err("consumer refused the frame".into())
        });
        assert!(error.is_err());
        assert_eq!(counts.answers_freed.load(Ordering::SeqCst), 2);
        let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            session.with_frame("", &json!({}), [1, 1], |_| -> Result<()> {
                panic!("consumer panic")
            })
        }));
        assert!(panic.is_err());
        assert_eq!(counts.answers_freed.load(Ordering::SeqCst), 3);
        assert!(session.frame_answer(c"", c"null-reply", [1, 1]).is_err());
        assert_eq!(counts.answers_freed.load(Ordering::SeqCst), 3);
        Ok(())
    }

    #[test]
    fn text_transfer_leaves_one_release_to_the_c_consumer() -> Result<()> {
        let mut session = API.session()?;
        let counts = counts(&session);
        let answer = session.text_answer(c"", c"{}", [1, 1])?;
        assert_eq!(answer.json()?, json!({}));
        let pointer = answer.into_raw();
        assert_eq!(counts.answers_freed.load(Ordering::SeqCst), 0);
        // SAFETY: into_raw transferred this live allocation to its C consumer.
        unsafe { free_answer(pointer.cast()) };
        assert_eq!(counts.answers_freed.load(Ordering::SeqCst), 1);
        Ok(())
    }

    #[test]
    fn answers_can_outlive_the_session_but_keep_the_api() -> Result<()> {
        let mut session = API.session()?;
        let counts = counts(&session);
        let text = session.text_answer(c"", c"{}", [1, 1])?;
        let frame = session.frame_answer(c"", c"{}", [1, 1])?;
        drop(session);
        assert_eq!(counts.sessions_freed.load(Ordering::SeqCst), 1);
        assert_eq!(text.json()?, json!({}));
        assert!(crate::frame_packet::decode_packet(frame.as_bytes()).is_ok());
        drop(text);
        drop(frame);
        assert_eq!(counts.answers_freed.load(Ordering::SeqCst), 2);
        Ok(())
    }

    #[test]
    fn interior_nul_is_rejected_before_an_engine_call() -> Result<()> {
        let mut session = API.session()?;
        let counts = counts(&session);
        assert!(session.call("bad\0html", &json!({}), [1, 1]).is_err());
        assert!(
            session
                .with_frame("bad\0html", &json!({}), [1, 1], |_| Ok(()))
                .is_err()
        );
        assert_eq!(counts.calls.load(Ordering::SeqCst), 0);
        Ok(())
    }

    #[test]
    fn failed_session_creation_returns_an_error() {
        unsafe extern "C" fn null_session() -> *mut c_void {
            std::ptr::null_mut()
        }
        // SAFETY: null_session declines creation; other functions keep the same ABI.
        let api =
            unsafe { SessionApi::new(null_session, free_session, call, call_bin, free_answer) };
        assert!(api.session().is_err());
    }
}
