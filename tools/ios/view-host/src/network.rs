//! The iOS network loader of the browser (https://github.com/danbri/factoidal-core/issues/1473,
//! step 2). The engine decides each request, redirect and cookie (`native-core`
//! `loading::TransferJob`, the same controller as the desktop host). This module moves bytes:
//! the desktop's HTTP/1.1 codec binding (`http1.rs`), socket worker (`socket_http1.rs`) and TLS
//! stream (`tls.rs`), with the engine exports from the static table of `engine::Library`.
//!
//! The load runs on the navigation thread (`browser_host::Background`), with a new engine session
//! that only that thread uses until the main thread commits it. After the document, the
//! subresources that the engine asks for (`subresources.rs`): stylesheets, imports, classic
//! scripts, images and web fonts, with the desktop's limits.
//!
//! Script network (fetch, XMLHttpRequest) uses the same worker and TLS stream through
//! `script_answer` (`script_network.rs`).
//!
//! Open items of issue 1473: downloads are refused; the late image phase is not connected.

use std::ffi::{CStr, CString, c_char};
use std::ptr::NonNull;
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use bubblepop_native_core::loading::{
    DownloadDecision, Fetched, NavigationRequest, NetworkSession, Transfer, TransferJob,
    TransferStep, download_decision,
};
use bubblepop_native_core::navigation::FormPost;
use bubblepop_native_core::query::EngineQuery;
use bubblepop_native_core::{Session, SessionId};
use serde_json::{Value, json};

use crate::Result;
use crate::browser_host::LoadFailure;
use crate::engine::LIBRARY;
use crate::http1::Http1;
use crate::socket_http1::{self, SocketWorker};
use crate::subresources::{self, Resources, Transport};

/// The desktop's limits (`native-desktop/src/network.rs`).
const MAX_DOCUMENT: usize = 16 * 1024 * 1024;
const NAVIGATION_TIMEOUT: Duration = Duration::from_secs(10);

/// One generation: the whole transfer runs in this call with the new session.
const GENERATION: u64 = 0;

fn worker() -> Result<&'static SocketWorker> {
    static WORKER: OnceLock<std::io::Result<SocketWorker>> = OnceLock::new();
    WORKER
        .get_or_init(|| {
            SocketWorker::launch(crate::tls::connect_stream)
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

/// A document from the network with its subresources.
pub(crate) struct Loaded {
    pub url: String,
    pub source: String,
    pub resources: Resources,
}

/// The host's fact about a wire that failed before a response, for the engine's
/// `navigationFailure` (`wire_fact.rs`): the operating system's error kind, named, and its raw
/// error number. The engine decides which facts show the offline page.
pub(crate) fn wire_fact(wire: &Value, error: &(dyn std::error::Error + 'static)) -> crate::wire_fact::WireFact {
    crate::wire_fact::wire_fact(wire["resolve"] == true, error,
        |inner| inner.downcast_ref::<rustls::Error>().is_some())
}

/// One transfer through the engine's controller (`TransferJob`): the engine decides each
/// request, redirect and cookie; this function moves the bytes. It blocks until the transfer
/// ends or `deadline` passes: call it on the navigation thread, not the main thread. A failure
/// is a `LoadFailure` with the fact of the last wire that failed (`wire_fact`; `timeout` when
/// the deadline passed).
fn transfer(
    net: &mut Net<'_, '_>,
    codec: &Http1<'_>,
    operation: &'static str,
    start: Value,
    limit: usize,
    deadline: Instant,
) -> Result<(Transfer, u32)> {
    let mut failed: Option<crate::wire_fact::WireFact> = None;
    let fail = |error: Box<dyn std::error::Error>, failed: Option<crate::wire_fact::WireFact>| -> Box<dyn std::error::Error> {
        let past = Instant::now() >= deadline;
        let (transport, errno) = match failed {
            Some(wire) => (wire.fact, wire.errno),
            None => (if past { "timeout" } else { "" }, 0),
        };
        let failure = LoadFailure { why: error.to_string(), status: 0, transport: transport.to_owned(),
            errno, os: crate::wire_fact::OS_FAMILY.to_owned() };
        // Every failed transfer writes one line with the facts that go to the engine.
        eprintln!("{}", json!({"bubblepopNetwork":"transferFailed","operation":operation,
            "error":failure.why,"fact":failure.transport,"errno":errno,"os":failure.os,
            "pastDeadline":past}));
        Box::new(failure)
    };
    let mut job = TransferJob::start(net, GENERATION, operation, start, limit)?;
    let mut wires = 0u32;
    loop {
        // A cancelled load (a newer navigation of the tab, Stop) starts no new wire.
        let alive = Instant::now() < deadline && !crate::browser_host::load_cancelled();
        let step = match job.next(net, GENERATION, alive) {
            Ok(step) => step,
            Err(error) => return Err(fail(error, failed)),
        };
        match step {
            TransferStep::Done(done) => return Ok((done.into_buffered()?, wires)),
            TransferStep::Wire(ticket) => {
                wires += 1;
                let result = pollster::block_on(socket_http1::complete_wire(
                    codec,
                    worker()?,
                    ticket.wire(),
                    ticket.body_limit(),
                    deadline,
                    false,
                ));
                let reply = match result {
                    Ok((head, bytes)) => ticket.reply(head, bytes),
                    Err(error) => {
                        let fact = wire_fact(ticket.wire(), error.as_ref());
                        eprintln!(
                            "{}",
                            json!({"bubblepopNetwork":"wireFailed","operation":operation,
                                "error":error.to_string(),"debug":format!("{error:?}"),
                                "fact":fact.fact,"errno":fact.errno,
                                "os":crate::wire_fact::OS_FAMILY,
                                "resolve":ticket.wire()["resolve"] == true})
                        );
                        failed = Some(fact);
                        ticket.failed()
                    }
                };
                if let Err(error) = job.answer(net, GENERATION, reply) {
                    return Err(fail(error, failed));
                }
            }
        }
    }
}

/// Loads the document at `url` through the network in `session`, then the subresources that
/// the engine asks for (`subresources.rs`): answers the final URL (after the redirects that the
/// engine followed), the decoded HTML source and the subresources. A subresource that fails is
/// left out (the engine lays out without it, or the stylesheet failure is in the requests).
pub(crate) fn load_page(
    session: &mut Session<'_>,
    jar: &mut Option<String>,
    url: &str,
    initiator: &str,
    post: Option<&FormPost>,
) -> Result<Loaded> {
    let started = Instant::now();
    let deadline = started + NAVIGATION_TIMEOUT;
    let codec = Http1::load(&LIBRARY)?;
    let request = NavigationRequest {
        url,
        initiator,
        post,
    };
    let (transfer, wires) = {
        let mut net = Net { session: &mut *session, jar: &mut *jar };
        transfer(&mut net, &codec, "navigation", request.start(), MAX_DOCUMENT, deadline)?
    };
    crate::browser_host::load_fact(crate::browser_host::LoadStep::Document);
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
    let (encoding, source) = decode_document(&fetched.bytes, &fetched.content_type)?;
    let document_ms = started.elapsed().as_secs_f64() * 1000.0;
    let mut transport = IosTransport { jar, codec: &codec, fetches: 0, bytes: 0 };
    let mut resources =
        match subresources::load(session, &mut transport, &source, &fetched.url, &encoding) {
            Ok(resources) => resources,
            Err(error) => {
                eprintln!(
                    "{}",
                    json!({"bubblepopNetwork":"subresourcesFailed","url":fetched.url,
                        "error":error.to_string()})
                );
                Resources::default()
            }
        };
    resources.response_headers = fetched.headers.clone();
    eprintln!(
        "{}",
        json!({"bubblepopNetwork":"document","url":fetched.url,"bytes":fetched.bytes.len(),
            "contentType":fetched.content_type,"wires":wires,"documentMs":document_ms,
            "subresourceFetches":transport.fetches,"subresourceBytes":transport.bytes,
            "stylesheets":resources.stylesheets.len(),
            "stylesheetFailures":resources.stylesheet_failures.len(),
            "imported":resources.imported.len(),"scripts":resources.scripts.len(),
            "images":resources.images.len(),"webFonts":resources.web_fonts.len(),
            "ms":started.elapsed().as_secs_f64() * 1000.0,
            "tlsRoots":crate::tls_roots::name(crate::tls_roots::current())})
    );
    Ok(Loaded {
        url: fetched.url,
        source,
        resources,
    })
}

/// Socket workers of script network: one for each thread that `script_network` may run
/// (`MAX_LIVE_TRANSFERS`) and one for a synchronous effect of the main thread. A worker
/// resolves and connects one job at a time (`socket_http1`: one queue slot); a wire holds its
/// worker for the whole exchange, so wires never refuse each other as "busy".
const SCRIPT_WORKERS: usize = crate::script_network::MAX_LIVE_TRANSFERS + 1;

static SCRIPT_LANES: [std::sync::Mutex<Option<SocketWorker>>; SCRIPT_WORKERS] =
    [const { std::sync::Mutex::new(None) }; SCRIPT_WORKERS];

/// The byte transport of script network wires (`script_network::Answer`): one DNS lookup or
/// one HTTP exchange through a socket worker of `SCRIPT_LANES` with the TLS stream of the
/// navigation path, as the desktop's `network::script_wire`. It blocks until the reply or the
/// deadline: the script network threads call it, and the main thread only for a synchronous
/// effect (`netSync`). A wire that finds no free worker gets the failure reply.
pub(crate) fn script_answer() -> crate::script_network::Answer {
    std::sync::Arc::new(|wire: &Value, deadline: Instant| {
        let reply = (|| -> Result<Value> {
            let mut lane = SCRIPT_LANES
                .iter()
                .find_map(|lane| match lane.try_lock() {
                    Ok(lane) => Some(lane),
                    // A panic during an earlier wire: the worker value stays usable.
                    Err(std::sync::TryLockError::Poisoned(lane)) => Some(lane.into_inner()),
                    Err(std::sync::TryLockError::WouldBlock) => None,
                })
                .ok_or("every script network worker is in use")?;
            if lane.is_none() {
                *lane = Some(SocketWorker::launch(crate::tls::connect_stream)?);
            }
            let worker = lane.as_ref().ok_or("no script network worker")?;
            let codec = Http1::load(&LIBRARY)?;
            let (head, body) = pollster::block_on(socket_http1::complete_wire(
                &codec, worker, wire, MAX_DOCUMENT, deadline, false,
            ))?;
            Ok(bubblepop_native_core::script_network::exchange_reply(head, &body))
        })();
        reply.unwrap_or_else(|error| {
            eprintln!(
                "{}",
                json!({"bubblepopNetwork":"scriptWireFailed","id":wire["id"],
                    "error":error.to_string()})
            );
            bubblepop_native_core::script_network::failure(wire)
        })
    })
}

/// The subresources of the offline page (`offline_page.rs`): the files of its folder, with the
/// engine's decode, image and font calls. `url` is the document URL (`foafnaut://offline`).
pub(crate) fn load_offline(session: &mut Session<'_>, page: &crate::offline_page::OfflinePage,
    url: &str) -> Result<Resources> {
    let mut transport = crate::offline_page::Bundled { page, inner: EngineCalls };
    subresources::load(session, &mut transport, page.source(), url, "utf-8")
}

/// The engine's decode, image and font calls with no network transfer.
struct EngineCalls;

impl<'api> Transport<Session<'api>> for EngineCalls {
    fn fetch(&mut self, _: &mut Session<'api>, _: &str, url: &str, _: &str, _: usize, _: Instant)
    -> Result<Fetched> {
        Err(format!("no network transfer for {url}").into())
    }

    fn decode(&mut self, bytes: &[u8], content_type: &str, encoding: &str, kind: &str)
    -> Result<String> {
        decode_resource(bytes, content_type, encoding, kind)
    }

    fn image(&mut self, page: &mut Session<'api>, bytes: &[u8], key: &str, sha256: &str)
    -> Result<()> {
        install_image(page, bytes, key, sha256)
    }

    fn font(&mut self, page: &mut Session<'api>, bytes: &[u8], sha256: &str) -> Result<()> {
        install_font(page, bytes, sha256)
    }
}

/// The iOS transfers of `subresources::load`: the engine's `subresource` transfer through the
/// same socket worker and TLS stream as the document, and the engine's decode, image and font
/// exports of the static library.
struct IosTransport<'j, 'c> {
    jar: &'j mut Option<String>,
    codec: &'c Http1<'c>,
    fetches: u32,
    bytes: usize,
}

impl<'api> Transport<Session<'api>> for IosTransport<'_, '_> {
    fn fetch(
        &mut self,
        page: &mut Session<'api>,
        kind: &str,
        url: &str,
        document_url: &str,
        limit: usize,
        deadline: Instant,
    ) -> Result<Fetched> {
        if crate::browser_host::load_cancelled() {
            return Err("the load was cancelled".into());
        }
        self.fetches += 1;
        crate::browser_host::load_fact(crate::browser_host::LoadStep::ResourceStarted);
        let mut net = Net { session: page, jar: &mut *self.jar };
        let start = json!({"kind":kind,"url":url,"documentURL":document_url});
        let fetched = transfer(&mut net, self.codec, "subresource", start, limit, deadline);
        crate::browser_host::load_fact(crate::browser_host::LoadStep::ResourceDone);
        let (transfer, _) = fetched?;
        self.bytes += transfer.fetched.bytes.len();
        Ok(transfer.fetched)
    }

    fn decode(&mut self, bytes: &[u8], content_type: &str, encoding: &str, kind: &str)
    -> Result<String> {
        decode_resource(bytes, content_type, encoding, kind)
    }

    fn image(&mut self, page: &mut Session<'api>, bytes: &[u8], key: &str, sha256: &str)
    -> Result<()> {
        install_image(page, bytes, key, sha256)
    }

    fn font(&mut self, page: &mut Session<'api>, bytes: &[u8], sha256: &str) -> Result<()> {
        install_font(page, bytes, sha256)
    }
}

/// `web_resource_decode_call_bin`: the text of a style or script resource.
fn decode_resource(bytes: &[u8], content_type: &str, encoding: &str, kind: &str) -> Result<String> {
    let content_type = CString::new(content_type)?;
    let encoding = CString::new(encoding)?;
    let kind = CString::new(kind)?;
    let length = u32::try_from(bytes.len())?;
    // SAFETY: the engine copies the byte slice and the strings before it returns.
    // On the engine thread (`engine_thread`): the engine parses these bytes there.
    let result = crate::engine_thread::run(|| crate::engine_thread::Sent(unsafe {
        web_resource_decode_call_bin(
            bytes.as_ptr(),
            length,
            content_type.as_ptr(),
            encoding.as_ptr(),
            kind.as_ptr(),
        )
    })).0;
    // SAFETY: an owned engine answer of this library.
    let answer = unsafe { crate::SESSION_API.read_answer(result) }?;
    Ok(answer["source"]
        .as_str()
        .ok_or("the engine returned no decoded resource")?
        .to_owned())
}

/// Installs image bytes in the session (`web_session_image_call_bin`).
fn install_image(page: &mut Session<'_>, bytes: &[u8], key: &str, sha256: &str) -> Result<()> {
    let key = CString::new(key)?;
    let sha256 = CString::new(sha256)?;
    let length = u32::try_from(bytes.len())?;
    // SAFETY: the session is live and exclusively borrowed; the shim copies the inputs.
    let handle = crate::engine_thread::Sent(page.handle().as_ptr());
    // On the engine thread (`engine_thread`): the engine parses these bytes there.
    let result = crate::engine_thread::run(move || {
        let handle = handle;
        crate::engine_thread::Sent(unsafe {
            web_session_image_call_bin(handle.0, bytes.as_ptr(), length, key.as_ptr(),
                sha256.as_ptr())
        })
    }).0;
    // SAFETY: an owned engine answer of this library.
    unsafe { crate::SESSION_API.read_answer(result) }?;
    Ok(())
}

/// Installs web font bytes in the session (`web_session_font_call_bin`).
fn install_font(page: &mut Session<'_>, bytes: &[u8], sha256: &str) -> Result<()> {
    let sha256 = CString::new(sha256)?;
    let length = u32::try_from(bytes.len())?;
    // SAFETY: as `image`. The family's URL binding comes from the document layout
    // (fallback mode 2, as the desktop's `load_web_font`).
    let handle = crate::engine_thread::Sent(page.handle().as_ptr());
    // On the engine thread (`engine_thread`): the engine parses these bytes there.
    let result = crate::engine_thread::run(move || {
        let handle = handle;
        crate::engine_thread::Sent(unsafe {
            crate::web_session_font_call_bin(handle.0, bytes.as_ptr(), length, c"".as_ptr(),
                sha256.as_ptr(), 2)
        })
    }).0;
    // SAFETY: an owned engine answer of this library.
    unsafe { crate::SESSION_API.read_answer(result) }?;
    Ok(())
}

unsafe extern "C" {
    fn web_resource_decode_call_bin(
        bytes: *const u8,
        length: u32,
        content_type: *const c_char,
        environment: *const c_char,
        kind: *const c_char,
    ) -> *mut c_char;
    fn web_session_image_call_bin(
        session: *mut std::ffi::c_void,
        bytes: *const u8,
        length: u32,
        key: *const c_char,
        sha256: *const c_char,
    ) -> *mut c_char;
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
/// Answers the label and the text.
fn decode_document(bytes: &[u8], content_type: &str) -> Result<(String, String)> {
    let content_type = CString::new(content_type)?;
    let empty = c"";
    let length = u32::try_from(bytes.len())?;
    // SAFETY: the engine copies the byte slice and the strings before it returns.
    // On the engine thread (`engine_thread`): the engine parses these bytes there.
    let result = crate::engine_thread::run(|| crate::engine_thread::Sent(unsafe {
        web_document_decode2_call_bin(
            bytes.as_ptr(),
            length,
            content_type.as_ptr(),
            empty.as_ptr(),
            empty.as_ptr(),
        )
    })).0;
    let result = NonNull::new(result).ok_or("the engine returned no decoded document")?;
    // SAFETY: an owned, NUL-terminated engine string, released below with web_render_free.
    let text = unsafe { CStr::from_ptr(result.as_ptr()) }
        .to_str()
        .map(|text| {
            text.split_once('\n')
                .map(|(label, html)| (label.to_owned(), html.to_owned()))
        });
    unsafe { crate::web_render_free(result.as_ptr().cast()) };
    text?.ok_or_else(|| "the engine returned no encoding label".into())
}
