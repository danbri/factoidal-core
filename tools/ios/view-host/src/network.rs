//! The iOS network loader of the browser (https://github.com/danbri/factoidal-core/issues/1473,
//! step 2). The engine decides each request, redirect and cookie (`native-core`
//! `loading::TransferJob`, the same controller as the desktop host). This module moves bytes:
//! the desktop's HTTP/1.1 codec binding (`http1.rs`), socket worker (`socket_http1.rs`) and TLS
//! stream (`tls.rs`), with the engine exports from the static table of `engine::Library`.
//!
//! Open items of issue 1473: the load blocks the main thread (bounded by the desktop's
//! navigation deadline of 10 s); cookies are kept in memory only; stylesheets, images and
//! scripts of the page are not fetched; downloads are refused.

use std::ffi::{CStr, CString, c_char};
use std::ptr::NonNull;
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use bubblepop_native_core::loading::{
    DownloadDecision, NavigationRequest, NetworkSession, TransferJob, TransferStep,
    download_decision,
};
use bubblepop_native_core::navigation::FormPost;
use bubblepop_native_core::query::EngineQuery;
use bubblepop_native_core::{Session, SessionId};
use serde_json::{Value, json};

use crate::Result;
use crate::engine::LIBRARY;
use crate::http1::Http1;
use crate::socket_http1::{self, ByteStream, SocketWorker};
use crate::tls::TlsStream;

/// The desktop's limits (`native-desktop/src/network.rs`).
const MAX_DOCUMENT: usize = 16 * 1024 * 1024;
const NAVIGATION_TIMEOUT: Duration = Duration::from_secs(10);

/// One generation: the whole transfer runs in this call with the new session.
const GENERATION: u64 = 0;

fn worker() -> Result<&'static SocketWorker> {
    static WORKER: OnceLock<std::io::Result<SocketWorker>> = OnceLock::new();
    WORKER
        .get_or_init(|| {
            SocketWorker::launch(|socket, name, deadline| {
                TlsStream::connect(socket, name, deadline)
                    .map(|stream| Box::new(stream) as Box<dyn ByteStream>)
            })
        })
        .as_ref()
        .map_err(|error| error.to_string().into())
}

/// The engine session with the browser's cookie jar (in memory: the engine's opaque jar text,
/// as the desktop's `Session::call_network` keeps it, without the profile file).
struct Net<'s, 'api> {
    session: &'s mut Session<'api>,
    jar: &'s mut Option<String>,
}

impl EngineQuery for Net<'_, '_> {
    fn call(&mut self, html: &str, request: &Value, size: [u32; 2]) -> Result<Value> {
        self.session.call(html, request, size)
    }
}

impl NetworkSession for Net<'_, '_> {
    fn session_id(&self) -> SessionId {
        self.session.id()
    }

    fn call_network(&mut self, mut request: Value) -> Result<Value> {
        if self.jar.is_some() || request["answer"]["headers"].is_array() {
            let now = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)?
                .as_secs();
            request["cookieNow"] = now.into();
        }
        if let Some(jar) = self.jar.as_ref() {
            request["cookieJar"] = Value::String(jar.clone());
        }
        let mut answer = self.session.call("", &request, [1, 1])?;
        if let Some(jar) = answer
            .as_object_mut()
            .and_then(|fields| fields.remove("cookieJar"))
        {
            let Value::String(jar) = jar else {
                return Err("invalid native cookie jar reply".into());
            };
            *self.jar = Some(jar);
        }
        Ok(answer)
    }
}

/// Loads the document at `url` through the network in `session`: answers the final URL (after
/// the redirects that the engine followed) and the decoded HTML source.
pub(crate) fn load_document(
    session: &mut Session<'_>,
    jar: &mut Option<String>,
    url: &str,
    initiator: &str,
    post: Option<&FormPost>,
) -> Result<(String, String)> {
    let started = Instant::now();
    let deadline = started + NAVIGATION_TIMEOUT;
    let codec = Http1::load(&LIBRARY)?;
    let mut net = Net { session, jar };
    let request = NavigationRequest {
        url,
        initiator,
        post,
    };
    let mut job = TransferJob::start(
        &mut net,
        GENERATION,
        "navigation",
        request.start(),
        MAX_DOCUMENT,
    )?;
    let mut wires = 0u32;
    let transfer = loop {
        match job.next(&mut net, GENERATION, Instant::now() < deadline)? {
            TransferStep::Done(done) => break done.into_buffered()?,
            TransferStep::Wire(ticket) => {
                wires += 1;
                let result = pollster::block_on(socket_http1::complete_wire(
                    &codec,
                    worker()?,
                    ticket.wire(),
                    ticket.body_limit(),
                    deadline,
                    false,
                ));
                let reply = match result {
                    Ok((head, bytes)) => ticket.reply(head, bytes),
                    Err(error) => {
                        eprintln!(
                            "{}",
                            json!({"bubblepopNetwork":"wireFailed","url":url,
                                "error":error.to_string()})
                        );
                        ticket.failed()
                    }
                };
                job.answer(&mut net, GENERATION, reply)?;
            }
        }
    };
    match download_decision(&transfer.done)? {
        DownloadDecision::Show => {}
        DownloadDecision::Save { name } => {
            eprintln!(
                "{}",
                json!({"bubblepopNetwork":"downloadRefused","url":transfer.fetched.url,
                    "name":name,"issue":"https://github.com/danbri/factoidal-core/issues/1473"})
            );
            return Err(format!(
                "the iOS host does not save downloads yet: {name} \
                 (https://github.com/danbri/factoidal-core/issues/1473)"
            )
            .into());
        }
        DownloadDecision::Refuse { reason } => return Err(reason.into()),
    }
    let fetched = transfer.fetched;
    let source = decode_document(&fetched.bytes, &fetched.content_type)?;
    eprintln!(
        "{}",
        json!({"bubblepopNetwork":"document","url":fetched.url,"bytes":fetched.bytes.len(),
            "contentType":fetched.content_type,"wires":wires,
            "ms":started.elapsed().as_secs_f64() * 1000.0,
            "tlsRoots":crate::tls_roots::name(crate::tls_roots::current())})
    );
    Ok((fetched.url, source))
}

unsafe extern "C" {
    fn web_document_decode2_call_bin(
        bytes: *const u8,
        length: u32,
        content_type: *const c_char,
        fallback: *const c_char,
        locale: *const c_char,
    ) -> *mut c_char;
}

/// The engine's HTML decoding (encoding sniffing of WHATWG Encoding and HTML), as the desktop's
/// `Engine::decode_document`: the answer is the encoding label, a line feed, then the text.
fn decode_document(bytes: &[u8], content_type: &str) -> Result<String> {
    let content_type = CString::new(content_type)?;
    let empty = c"";
    let length = u32::try_from(bytes.len())?;
    // SAFETY: the engine copies the byte slice and the strings before it returns.
    let result = unsafe {
        web_document_decode2_call_bin(
            bytes.as_ptr(),
            length,
            content_type.as_ptr(),
            empty.as_ptr(),
            empty.as_ptr(),
        )
    };
    let result = NonNull::new(result).ok_or("the engine returned no decoded document")?;
    // SAFETY: an owned, NUL-terminated engine string, released below with web_render_free.
    let text = unsafe { CStr::from_ptr(result.as_ptr()) }
        .to_str()
        .map(|text| text.split_once('\n').map(|(_, html)| html.to_owned()));
    unsafe { crate::web_render_free(result.as_ptr().cast()) };
    text?.ok_or_else(|| "the engine returned no encoding label".into())
}
