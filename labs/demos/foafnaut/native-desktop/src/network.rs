use std::ffi::c_void;
use std::future::Future;
use std::pin::Pin;
use std::ptr::NonNull;
use std::sync::OnceLock;
use std::task::{Context, Poll};
use std::time::{Duration, Instant};

use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::download::{Download, DownloadWriter, Navigation};
use crate::engine::Session;
use crate::http1::{Http1, stream::Http1Stream};
use crate::socket_http1::{self, ByteStream, SocketWorker};
use crate::tls::TlsStream;
use std::path::Path;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const MAX_DOCUMENT: usize = 16 * 1024 * 1024;
const NAVIGATION_TIMEOUT: Duration = Duration::from_secs(10);
const MAX_STEPS: usize = 64;

fn socket_worker(
    slot: &'static OnceLock<std::io::Result<SocketWorker>>,
) -> Result<&'static SocketWorker> {
    slot.get_or_init(|| {
        SocketWorker::launch(|socket, name, deadline| {
            TlsStream::connect(socket, name, deadline)
                .map(|stream| Box::new(stream) as Box<dyn ByteStream>)
        })
    })
    .as_ref()
    .map_err(|error| error.to_string().into())
}

fn transfer_worker() -> Result<&'static SocketWorker> {
    static WORKER: OnceLock<std::io::Result<SocketWorker>> = OnceLock::new();
    socket_worker(&WORKER)
}

pub(crate) async fn script_wire(
    codec: &crate::http1::Http1<'_>,
    wire: &Value,
    deadline: Instant,
    background: bool,
) -> Result<Value> {
    // An asynchronous page request and a synchronous script continuation can
    // coexist with a document load. Each lane reuses the same byte transport.
    static ASYNC: OnceLock<std::io::Result<SocketWorker>> = OnceLock::new();
    static SYNC: OnceLock<std::io::Result<SocketWorker>> = OnceLock::new();
    let worker = socket_worker(if background { &ASYNC } else { &SYNC })?;
    let (mut answer, body) =
        socket_http1::complete_wire(codec, worker, wire, MAX_DOCUMENT, deadline, background)
            .await?;
    if answer.get("status").is_some() {
        answer["bodyBase64"] = json!(STANDARD.encode(body));
    }
    Ok(answer)
}

pub struct Fetched {
    pub url: String,
    pub content_type: String,
    pub headers: Vec<(String, String)>,
    pub bytes: Vec<u8>,
}

#[derive(Deserialize)]
#[serde(tag = "action", rename_all = "camelCase")]
enum DownloadDecision {
    Show,
    Save { name: String },
    Refuse { reason: String },
}

struct Transfer {
    fetched: Fetched,
    done: Value,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct FormPost {
    body_base64: String,
    body_type: String,
}

pub struct NavigationRequest<'a> {
    pub url: &'a str,
    pub initiator: &'a str,
    pub post: Option<&'a FormPost>,
}

impl<'a> NavigationRequest<'a> {
    pub fn get(url: &'a str, initiator: &'a str) -> Self {
        Self {
            url,
            initiator,
            post: None,
        }
    }

    fn start(self) -> Value {
        let mut start = json!({"op":"navigation","action":"start",
            "url":self.url,"method":"GET","initiator":self.initiator});
        if let Some(post) = self.post {
            start["method"] = json!("POST");
            start["bodyBase64"] = json!(post.body_base64);
            start["bodyType"] = json!(post.body_type);
        }
        start
    }
}

pub async fn navigation(
    session: &mut Session<'_>,
    request: NavigationRequest<'_>,
    background: bool,
    allow_download: bool,
) -> Result<Navigation<Fetched>> {
    if allow_download {
        let binding = session.http1_stream()?;
        return stream_navigation(
            session,
            &binding,
            transfer_worker()?,
            request,
            background,
            None,
        )
        .await;
    }
    let transfer = fetch(
        session,
        "navigation",
        request.start(),
        MAX_DOCUMENT,
        Instant::now() + NAVIGATION_TIMEOUT,
        background,
        transfer_worker,
    )
    .await?;
    classify_navigation(transfer)
}

fn classify_navigation(transfer: Transfer) -> Result<Navigation<Fetched>> {
    let Transfer { fetched, done } = transfer;
    match download_decision(&done)? {
        DownloadDecision::Show => Ok(Navigation::Page(fetched)),
        DownloadDecision::Save { name } => Ok(Navigation::Download(Download::buffered(
            name,
            fetched.url,
            fetched.bytes,
        ))),
        DownloadDecision::Refuse { reason } => Err(reason.into()),
    }
}

fn download_decision(done: &Value) -> Result<DownloadDecision> {
    let effect = done
        .get("download")
        .ok_or("navigation reply has no download effect")?;
    Ok(DownloadDecision::deserialize(effect)?)
}

async fn stream_navigation(
    session: &mut Session<'_>,
    binding: &Http1Stream<'_>,
    worker: &SocketWorker,
    request: NavigationRequest<'_>,
    background: bool,
    directory: Option<&Path>,
) -> Result<Navigation<Fetched>> {
    let deadline = Instant::now() + NAVIGATION_TIMEOUT;
    let mut answer = session.call_network(request.start())?;

    for _ in 0..MAX_STEPS {
        if let Some(reason) = answer["fail"].as_str() {
            return Err(reason.to_owned().into());
        }
        if let Some(done) = answer.get("done") {
            let inline = inline_document(done, MAX_DOCUMENT)?;
            return classify_navigation(Transfer {
                fetched: inline,
                done: done.clone(),
            });
        }
        let id = answer["id"].as_u64().ok_or("transfer result has no ID")?;
        if Instant::now() >= deadline {
            break;
        }
        let wire = &answer["wire"];
        match socket_http1::begin_stream(binding, worker, wire, MAX_DOCUMENT, deadline, background)
            .await
        {
            Ok(socket_http1::StreamStart::Resolve(head)) => {
                answer = transfer_answer(session, "navigation", id, &head)?;
            }
            Ok(socket_http1::StreamStart::Head { response, body }) => {
                let head = json!({
                    "id":response.id,"status":response.status,"statusText":response.status_text,"headers":response.headers,
                });
                answer = transfer_answer(session, "navigation", id, &head)?;
                if let Some(done) = answer.get("done") {
                    let decision = download_decision(done)?;
                    return finish_stream(body, done, decision, directory, response.headers).await;
                }
                // A redirect/refusal discards the old codec continuation and closes its socket.
                drop(body);
            }
            Err(_) => {
                let failure = if wire["resolve"] == true {
                    json!({"id":id,"addresses":[]})
                } else {
                    json!({"id":id,"status":0})
                };
                answer = transfer_answer(session, "navigation", id, &failure)?;
            }
        }
    }
    if let Some(id) = answer["id"].as_u64() {
        session.call(
            "",
            &json!({"op":"navigation","action":"cancel","id":id}),
            [1, 1],
        )?;
    }
    Err("transfer exceeded the host time or step limit".into())
}

fn transfer_answer(
    session: &mut Session<'_>,
    operation: &str,
    id: u64,
    head: &Value,
) -> Result<Value> {
    let mut request = json!({"op":operation,"action":"answer","id":id,"answer":head});
    if operation == "navigation" {
        request["nativeDownload"] = json!(true);
    }
    session.call_network(request)
}

async fn finish_stream(
    mut body: socket_http1::StreamBody<'_>,
    done: &Value,
    decision: DownloadDecision,
    directory: Option<&Path>,
    headers: Vec<(String, String)>,
) -> Result<Navigation<Fetched>> {
    let url = done["url"]
        .as_str()
        .ok_or("transfer result has no URL")?
        .to_owned();
    match decision {
        DownloadDecision::Show => {
            let mut bytes = Vec::new();
            while let Some(chunk) = body.chunk().await? {
                bytes.extend_from_slice(&chunk);
            }
            Ok(Navigation::Page(Fetched {
                url,
                bytes,
                content_type: done["type"].as_str().unwrap_or_default().to_owned(),
                headers,
            }))
        }
        DownloadDecision::Save { name } => {
            let mut writer = match DownloadWriter::start(directory, name.clone(), url.clone()) {
                Ok(writer) => writer,
                Err(error) => return Ok(Navigation::Download(Download::failed(name, url, error))),
            };
            loop {
                let chunk = match body.chunk().await {
                    Ok(Some(chunk)) => chunk,
                    Ok(None) => return Ok(Navigation::Download(writer.finish())),
                    Err(error) => {
                        let error = error.downcast::<std::io::Error>().map_or_else(
                            |error| std::io::Error::other(error.to_string()),
                            |error| *error,
                        );
                        return Ok(Navigation::Download(writer.fail(error)));
                    }
                };
                if let Err(error) = writer.chunk(&chunk) {
                    return Ok(Navigation::Download(writer.fail(error)));
                }
            }
        }
        DownloadDecision::Refuse { reason } => Err(reason.into()),
    }
}

fn inline_document(done: &Value, limit: usize) -> Result<Fetched> {
    let encoded = done["bodyBase64"]
        .as_str()
        .ok_or("inline navigation has no body")?;
    if encoded.len() > limit.div_ceil(3) * 4 {
        return Err("inline resource exceeds the byte limit".into());
    }
    let bytes = STANDARD.decode(encoded)?;
    if bytes.len() > limit {
        return Err("inline resource exceeds the byte limit".into());
    }
    Ok(Fetched {
        url: done["url"]
            .as_str()
            .ok_or("transfer result has no URL")?
            .to_owned(),
        content_type: done["type"].as_str().unwrap_or_default().to_owned(),
        headers: Vec::new(),
        bytes,
    })
}

pub async fn subresource(
    session: &mut Session<'_>,
    kind: &str,
    url: &str,
    document_url: &str,
    limit: usize,
    deadline: Instant,
    background: bool,
) -> Result<Fetched> {
    fetch(
        session,
        "subresource",
        json!({"kind":kind,"url":url,"documentURL":document_url}),
        limit,
        deadline,
        background,
        transfer_worker,
    )
    .await
    .map(|transfer| transfer.fetched)
}

/// Fetch the image that Lean selected for a tab. Its lazy worker cannot hold
/// up the document lane where navigation, styles and page images are read.
pub async fn icon(
    session: &mut Session<'_>,
    url: &str,
    document_url: &str,
    deadline: Instant,
) -> Result<Vec<u8>> {
    fn icon_worker() -> Result<&'static SocketWorker> {
        static ICON: OnceLock<std::io::Result<SocketWorker>> = OnceLock::new();
        socket_worker(&ICON)
    }
    fetch(
        session,
        "subresource",
        json!({"kind":"image","url":url,"documentURL":document_url}),
        65_536,
        deadline,
        true,
        icon_worker,
    )
    .await
    .map(|transfer| transfer.fetched.bytes)
}

#[derive(Clone, Copy)]
struct TransferOptions {
    body_limit: usize,
    deadline: Instant,
    background: bool,
    worker: fn() -> Result<&'static SocketWorker>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct DocumentOwner {
    session: NonNull<c_void>,
    generation: u64,
}

impl DocumentOwner {
    pub(crate) fn new(session: &Session<'_>, generation: u64) -> Self {
        Self {
            session: session.identity(),
            generation,
        }
    }

    pub(crate) fn matches(self, session: &Session<'_>, generation: u64) -> bool {
        self == Self::new(session, generation)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct WireKey {
    owner: DocumentOwner,
    id: u64,
    step: usize,
}

struct TransferJob<'engine> {
    owner: DocumentOwner,
    operation: &'static str,
    options: TransferOptions,
    answer: Value,
    head: Value,
    bytes: Vec<u8>,
    binding: Option<Http1<'engine>>,
    pending: Option<WireKey>,
    steps: usize,
}

enum TransferStep<'engine> {
    Wire(WireEffect<'engine>),
    Done(Transfer),
}

/// A Lean-issued wire effect can wait without borrowing the document session.
struct WireEffect<'engine> {
    key: WireKey,
    wire: Value,
    binding: Option<Http1<'engine>>,
    options: TransferOptions,
}

struct WireReply {
    key: WireKey,
    head: Value,
    bytes: Vec<u8>,
}

impl WireEffect<'_> {
    async fn run(self) -> WireReply {
        let options = self.options;
        let result = async {
            let binding = self.binding.ok_or("missing engine HTTP codec")?;
            socket_http1::complete_wire(
                &binding,
                (options.worker)()?,
                &self.wire,
                options.body_limit,
                options.deadline,
                options.background,
            )
            .await
        }
        .await;
        let (head, bytes) = result.unwrap_or_else(|_| {
            let failure = if self.wire["resolve"] == true {
                json!({"id":self.key.id,"addresses":[]})
            } else {
                json!({"id":self.key.id,"status":0})
            };
            (failure, Vec::new())
        });
        WireReply {
            key: self.key,
            head,
            bytes,
        }
    }
}

impl<'engine> TransferJob<'engine> {
    fn start(
        session: &mut Session<'engine>,
        generation: u64,
        operation: &'static str,
        mut start: Value,
        options: TransferOptions,
    ) -> Result<Self> {
        start["op"] = json!(operation);
        start["action"] = json!("start");
        Ok(Self {
            owner: DocumentOwner::new(session, generation),
            operation,
            options,
            answer: session.call_network(start)?,
            head: Value::Null,
            bytes: Vec::new(),
            binding: None,
            pending: None,
            steps: 0,
        })
    }

    fn check_owner(&self, session: &Session<'_>, generation: u64) -> Result<()> {
        if !self.owner.matches(session, generation) {
            return Err("transfer belongs to a different document generation".into());
        }
        Ok(())
    }

    fn next(
        &mut self,
        session: &mut Session<'engine>,
        generation: u64,
    ) -> Result<TransferStep<'engine>> {
        self.check_owner(session, generation)?;
        if self.pending.is_some() {
            return Err("transfer is waiting for a wire reply".into());
        }
        if self.steps < MAX_STEPS {
            if let Some(done) = self.answer.get_mut("done") {
                let done = done.take();
                self.answer = Value::Null;
                return self.finish(done).map(TransferStep::Done);
            }
            if let Some(reason) = self.answer["fail"].as_str() {
                return Err(reason.to_owned().into());
            }
            let id = self.answer["id"]
                .as_u64()
                .ok_or("transfer result has no ID")?;
            if Instant::now() < self.options.deadline {
                self.steps += 1;
                let key = WireKey {
                    owner: self.owner,
                    id,
                    step: self.steps,
                };
                self.pending = Some(key);
                let wire = self.answer["wire"].take();
                if self.binding.is_none() {
                    self.binding = session.http1().ok();
                }
                return Ok(TransferStep::Wire(WireEffect {
                    key,
                    wire,
                    binding: self.binding,
                    options: self.options,
                }));
            }
        }
        self.cancel(session, generation)?;
        Err("transfer exceeded the host time or step limit".into())
    }

    fn answer(
        &mut self,
        session: &mut Session<'engine>,
        generation: u64,
        reply: WireReply,
    ) -> Result<()> {
        self.check_owner(session, generation)?;
        if self.pending != Some(reply.key) {
            return Err("wire reply does not match the outstanding transfer".into());
        }
        self.pending = None;
        self.answer = transfer_answer(session, self.operation, reply.key.id, &reply.head)?;
        if self.answer.get("done").is_some() {
            self.head = reply.head;
            self.bytes = reply.bytes;
        }
        Ok(())
    }

    /// A caller keeping this document alive must cancel after dropping its
    /// outstanding effect. Replacing or closing the document drops its session.
    fn cancel(&mut self, session: &mut Session<'engine>, generation: u64) -> Result<()> {
        self.check_owner(session, generation)?;
        if let Some(id) = self.answer["id"].as_u64() {
            session.call(
                "",
                &json!({"op":self.operation,"action":"cancel","id":id}),
                [1, 1],
            )?;
        }
        self.pending = None;
        self.answer = Value::Null;
        Ok(())
    }

    fn finish(&mut self, done: Value) -> Result<Transfer> {
        let url = done["url"].as_str().ok_or("transfer result has no URL")?;
        let content_type = done["type"].as_str().unwrap_or_default();
        let mut bytes = std::mem::take(&mut self.bytes);
        if let Some(encoded) = done["bodyBase64"].as_str() {
            let limit = self.options.body_limit;
            if encoded.len() > limit.div_ceil(3) * 4 {
                return Err("inline resource exceeds the byte limit".into());
            }
            bytes = STANDARD.decode(encoded)?;
            if bytes.len() > limit {
                return Err("inline resource exceeds the byte limit".into());
            }
        }
        let mut head = self.head.take();
        let headers = head
            .get_mut("headers")
            .map(Value::take)
            .map(serde_json::from_value)
            .transpose()?
            .unwrap_or_default();
        Ok(Transfer {
            fetched: Fetched {
                url: url.to_owned(),
                content_type: content_type.to_owned(),
                headers,
                bytes,
            },
            done,
        })
    }
}

type ImageWire<'a> = Pin<Box<dyn Future<Output = WireReply> + 'a>>;

pub(crate) struct ImageTransfer<'engine> {
    job: TransferJob<'engine>,
    wire: Option<ImageWire<'engine>>,
}

impl<'engine> ImageTransfer<'engine> {
    pub(crate) fn start(
        session: &mut Session<'engine>,
        generation: u64,
        url: &str,
        document_url: &str,
        body_limit: usize,
        deadline: Instant,
    ) -> Result<Self> {
        fn image_worker() -> Result<&'static SocketWorker> {
            static IMAGE: OnceLock<std::io::Result<SocketWorker>> = OnceLock::new();
            socket_worker(&IMAGE)
        }
        Ok(Self {
            job: TransferJob::start(
                session,
                generation,
                "subresource",
                json!({"kind":"image","url":url,"documentURL":document_url}),
                TransferOptions {
                    body_limit,
                    deadline,
                    background: true,
                    worker: image_worker,
                },
            )?,
            wire: None,
        })
    }

    pub(crate) fn advance(
        &mut self,
        session: &mut Session<'engine>,
        generation: u64,
        context: &mut Context<'_>,
    ) -> Poll<Result<Fetched>> {
        self.job.check_owner(session, generation)?;
        loop {
            if let Some(wire) = &mut self.wire {
                let Poll::Ready(reply) = wire.as_mut().poll(context) else {
                    return Poll::Pending;
                };
                self.wire = None;
                self.job.answer(session, generation, reply)?;
            }
            match self.job.next(session, generation)? {
                TransferStep::Wire(effect) => self.wire = Some(Box::pin(effect.run())),
                TransferStep::Done(transfer) => return Poll::Ready(Ok(transfer.fetched)),
            }
        }
    }
}

async fn fetch(
    session: &mut Session<'_>,
    operation: &'static str,
    start: Value,
    body_limit: usize,
    deadline: Instant,
    background: bool,
    worker: fn() -> Result<&'static SocketWorker>,
) -> Result<Transfer> {
    // The eager callers keep the document throughout this transfer. A late
    // caller instead supplies the active navigation generation on every step.
    const EAGER_GENERATION: u64 = 0;
    let options = TransferOptions {
        body_limit,
        deadline,
        background,
        worker,
    };
    let mut job = TransferJob::start(session, EAGER_GENERATION, operation, start, options)?;
    loop {
        match job.next(session, EAGER_GENERATION)? {
            TransferStep::Wire(effect) => {
                let reply = effect.run().await;
                job.answer(session, EAGER_GENERATION, reply)?;
            }
            TransferStep::Done(transfer) => return Ok(transfer),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render with HTTP ABI"]
    fn packaged_image_transfer_resumes_only_on_its_document_generation() -> Result<()> {
        use std::future::Future as _;
        use std::io::{self, BufRead, BufReader, Write};
        use std::net::TcpListener;
        use std::pin::pin;
        use std::sync::mpsc;
        use std::task::{Context, Poll, Waker};

        const TIMEOUT: Duration = Duration::from_secs(5);
        static FIXTURE_WORKER: OnceLock<SocketWorker> = OnceLock::new();
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let address = listener.local_addr()?;
        assert!(
            FIXTURE_WORKER
                .set(SocketWorker::launch_fixture(address)?)
                .is_ok()
        );
        let (seen, requested) = mpsc::channel();
        let (release, held) = mpsc::channel();
        let server = std::thread::spawn(move || -> io::Result<()> {
            let (mut socket, _) = listener.accept()?;
            socket.set_read_timeout(Some(TIMEOUT))?;
            socket.set_write_timeout(Some(TIMEOUT))?;
            let mut reader = BufReader::new(&mut socket);
            let mut line = String::new();
            reader.read_line(&mut line)?;
            assert_eq!(line, "GET /image.gif HTTP/1.1\r\n");
            while line != "\r\n" {
                line.clear();
                assert_ne!(reader.read_line(&mut line)?, 0);
            }
            seen.send(()).map_err(io::Error::other)?;
            held.recv_timeout(TIMEOUT).map_err(io::Error::other)?;
            socket.write_all(
                b"HTTP/1.1 200 OK\r\nContent-Type: image/gif\r\nContent-Length: 6\r\n\r\nGIF89a",
            )
        });

        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = crate::engine::Engine::open(Path::new(&library))?;
        let mut owner = engine.session()?;
        let mut other = engine.session()?;
        let root_url = format!("http://93.184.216.34:{}", address.port());
        let url = format!("{root_url}/image.gif");
        let request = json!({"kind":"image","url":url,"documentURL":format!("{root_url}/page")});
        let options = TransferOptions {
            body_limit: 64,
            deadline: Instant::now() + TIMEOUT,
            background: true,
            worker: || {
                FIXTURE_WORKER
                    .get()
                    .ok_or_else(|| "missing loopback worker".into())
            },
        };
        let generation = 7;
        let mut job = TransferJob::start(
            &mut owner,
            generation,
            "subresource",
            request.clone(),
            options,
        )?;
        assert!(job.next(&mut other, generation).is_err());
        assert!(job.next(&mut owner, generation + 1).is_err());
        assert!(requested.try_recv().is_err());

        let TransferStep::Wire(effect) = job.next(&mut owner, generation)? else {
            return Err("image transfer has no network effect".into());
        };
        let key = effect.key;
        let mut pending = pin!(effect.run());
        let mut cx = Context::from_waker(Waker::noop());
        let mut request_observed = false;
        while Instant::now() < options.deadline {
            assert!(pending.as_mut().poll(&mut cx).is_pending());
            if requested.try_recv().is_ok() {
                request_observed = true;
                break;
            }
            std::thread::sleep(Duration::from_millis(1));
        }
        assert!(
            request_observed,
            "loopback server never received the image request"
        );
        let scene = owner.call("<p>ready</p>", &json!({"op":"inspect"}), [320, 200])?;
        assert!(
            scene.is_object(),
            "the owner can inspect while its image body is held"
        );
        assert!(pending.as_mut().poll(&mut cx).is_pending());
        release.send(())?;

        let reply = loop {
            if let Poll::Ready(reply) = pending.as_mut().poll(&mut cx) {
                break reply;
            }
            assert!(Instant::now() < options.deadline);
            std::thread::sleep(Duration::from_millis(1));
        };
        let head = reply.head.clone();
        let bytes = reply.bytes.clone();
        let misplaced = |key| WireReply {
            key,
            head: head.clone(),
            bytes: bytes.clone(),
        };
        assert!(
            job.answer(&mut owner, generation + 1, misplaced(key))
                .is_err()
        );
        assert!(job.answer(&mut other, generation, misplaced(key)).is_err());
        let stale_step = WireKey {
            step: key.step - 1,
            ..key
        };
        assert!(
            job.answer(&mut owner, generation, misplaced(stale_step))
                .is_err()
        );
        let wrong_tab = WireKey {
            owner: DocumentOwner::new(&other, generation),
            ..key
        };
        assert!(
            job.answer(&mut owner, generation, misplaced(wrong_tab))
                .is_err()
        );
        job.answer(&mut owner, generation, reply)?;
        assert!(job.next(&mut owner, generation + 1).is_err());
        let TransferStep::Done(transfer) = job.next(&mut owner, generation)? else {
            return Err("the image effect did not finish".into());
        };
        assert_eq!(transfer.fetched.url, url);
        assert_eq!(transfer.fetched.content_type, "image/gif");
        assert_eq!(transfer.fetched.bytes, b"GIF89a");
        server.join().expect("held image fixture panicked")?;

        let mut abandoned =
            TransferJob::start(&mut owner, generation, "subresource", request, options)?;
        let TransferStep::Wire(effect) = abandoned.next(&mut owner, generation)? else {
            return Err("the second image has no network effect".into());
        };
        let key = effect.key;
        drop(effect);
        assert!(abandoned.cancel(&mut other, generation).is_err());
        assert!(abandoned.cancel(&mut owner, generation + 1).is_err());
        abandoned.cancel(&mut owner, generation)?;
        assert!(
            abandoned
                .answer(&mut owner, generation, misplaced(key))
                .is_err()
        );
        assert!(abandoned.next(&mut owner, generation).is_err());
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE and FOAFNAUT_TEST_STREAM_ENGINE to the native fixtures"]
    fn packaged_engine_transports_form_post_and_redirects_without_a_body() -> Result<()> {
        use std::io::{BufRead, BufReader, Read, Write};
        use std::net::TcpListener;

        let listener = TcpListener::bind(("127.0.0.1", 0))?;
        let address = listener.local_addr()?;
        let server = std::thread::spawn(move || -> std::io::Result<()> {
            for (start, body, reply) in [
                (
                    "POST /submit HTTP/1.1\r\n", "q=a+%26+b",
                    &b"HTTP/1.1 303 See Other\r\nLocation: /done\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"[..],
                ),
                (
                    "GET /done HTTP/1.1\r\n", "",
                    &b"HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nContent-Length: 4\r\nConnection: close\r\n\r\ndone"[..],
                ),
            ] {
                let (socket, _) = listener.accept()?;
                socket.set_read_timeout(Some(Duration::from_secs(3)))?;
                socket.set_write_timeout(Some(Duration::from_secs(3)))?;
                let mut wire = BufReader::new(socket);
                let mut line = String::new();
                wire.read_line(&mut line)?;
                assert_eq!(line, start);
                let mut length = 0;
                let mut content_type = None;
                loop {
                    line.clear();
                    if wire.read_line(&mut line)? == 0 || line == "\r\n" {
                        break;
                    }
                    let (key, value) = line.split_once(':').expect("header");
                    if key.eq_ignore_ascii_case("content-length") {
                        length = value.trim().parse().expect("Content-Length");
                    } else if key.eq_ignore_ascii_case("content-type") {
                        content_type = Some(value.trim().to_owned());
                    }
                }
                assert_eq!(length, body.len());
                assert_eq!(
                    content_type.as_deref(),
                    (!body.is_empty()).then_some("application/x-www-form-urlencoded")
                );
                let mut received = vec![0; length];
                wire.read_exact(&mut received)?;
                assert_eq!(received, body.as_bytes());
                wire.get_mut().write_all(reply)?;
            }
            Ok(())
        });
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = crate::engine::Engine::open(Path::new(&library))?;
        let mut session = engine.session()?;
        let post = FormPost {
            body_base64: STANDARD.encode(b"q=a+%26+b"),
            body_type: "application/x-www-form-urlencoded".to_owned(),
        };
        let url = format!("http://{address}/submit");
        assert!(session.http1_stream().is_ok());
        let Navigation::Page(result) = pollster::block_on(navigation(
            &mut session,
            NavigationRequest {
                url: &url,
                initiator: &url,
                post: Some(&post),
            },
            false,
            true,
        ))?
        else {
            return Err("form response became a file download".into());
        };
        assert_eq!(result.url, format!("http://{address}/done"));
        assert_eq!(result.bytes, b"done");
        server.join().expect("HTTP fixture panicked")?;
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to a matching renderer with native cookie support"]
    fn packaged_engine_merges_interleaved_cookie_updates_across_tabs() -> Result<()> {
        let path = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = crate::engine::Engine::open(Path::new(&path))?;
        let mut left = engine.session()?;
        let mut right = engine.session()?;
        let start = |session: &mut Session<'_>, op: &str, path: &str| -> Result<Value> {
            let reply = session.call_network(json!({
                "op":op,"action":"start","url":format!("https://a.example{path}"),
                "documentURL":"https://a.example/page","kind":"image"
            }))?;
            assert_eq!(reply["wire"]["resolve"], true);
            session.call_network(json!({
                "op":op,"action":"answer","id":reply["id"],
                "answer":{"addresses":["93.184.216.34"]}
            }))
        };
        let first = start(&mut left, "navigation", "/first")?;
        let second = start(&mut right, "navigation", "/second")?;
        let set = |session: &mut Session<'_>, wire: &Value, cookie: &str| -> Result<()> {
            let answer = session.call_network(json!({
                "op":"navigation","action":"answer","id":wire["id"],
                "answer":{"status":200,"headers":[["Set-Cookie",cookie]]}
            }))?;
            assert_eq!(answer["done"]["status"], 200);
            assert!(answer.get("cookieJar").is_none());
            Ok(())
        };
        set(&mut left, &first, "first=1; Path=/; Secure; HttpOnly")?;
        set(&mut right, &second, "second=2; Path=/; Secure")?;
        let reply = start(&mut right, "subresource", "/image")?;
        let headers = reply["wire"]["headers"]
            .as_array()
            .ok_or("missing headers")?;
        assert!(
            headers
                .iter()
                .any(|h| h == &json!(["Cookie", "first=1; second=2"]))
        );
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_download_decision_distinguishes_page_attachment_and_error() -> Result<()> {
        let path = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = crate::engine::Engine::open(Path::new(&path))?;
        let mut session = engine.session()?;
        let mut response =
            |status: u16, content_type: &str, disposition: Value| -> Result<Transfer> {
                const URL: &str = "https://example.net/report";
                let start = session.call_network(json!({
                    "op":"navigation","action":"start","url":URL
                }))?;
                let id = start["id"].as_u64().ok_or("missing navigation ID")?;
                let resolve = transfer_answer(
                    &mut session,
                    "navigation",
                    id,
                    &json!({"addresses":["93.184.216.34"]}),
                )?;
                assert_eq!(resolve["wire"]["url"], URL);
                let mut headers = vec![json!(["Content-Type", content_type])];
                headers.extend(
                    disposition
                        .as_array()
                        .ok_or("missing fixture header pairs")?
                        .iter()
                        .cloned(),
                );
                let mut answer = transfer_answer(
                    &mut session,
                    "navigation",
                    id,
                    &json!({"status":status,"headers":headers}),
                )?;
                let done = answer
                    .get_mut("done")
                    .map(Value::take)
                    .ok_or("missing final navigation reply")?;
                Ok(Transfer {
                    fetched: Fetched {
                        url: URL.into(),
                        content_type: content_type.into(),
                        headers: Vec::new(),
                        bytes: vec![0, 255, 42],
                    },
                    done,
                })
            };
        assert!(matches!(
            classify_navigation(response(200, "text/html", json!([]))?)?,
            Navigation::Page(_)
        ));
        let attachment = r#"attachment; filename="../../report.html""#;
        let headers = json!([["Content-Disposition", attachment]]);
        let Navigation::Download(download) =
            classify_navigation(response(200, "text/html", headers.clone())?)?
        else {
            return Err("the page-like attachment was admitted as a document".into());
        };
        assert_eq!(download.name, "_.._report.html");
        assert_eq!(download.buffered_bytes(), Some([0, 255, 42].as_slice()));
        assert!(matches!(
            classify_navigation(response(404, "text/html", headers.clone())?)?,
            Navigation::Page(_)
        ));
        let unsupported = classify_navigation(response(300, "text/html", headers)?);
        assert_eq!(
            unsupported.err().map(|error| error.to_string()).as_deref(),
            Some("the engine did not admit the navigation response"),
        );
        for (first, second) in [("inline", attachment), (attachment, "inline")] {
            let headers = json!([
                ["content-disposition", first],
                ["Content-Disposition", second]
            ]);
            let Navigation::Page(page) =
                classify_navigation(response(200, "text/html", headers.clone())?)?
            else {
                return Err("ambiguous disposition was used to download HTML".into());
            };
            assert_eq!(page.bytes, [0, 255, 42]);

            let Navigation::Download(download) =
                classify_navigation(response(200, "application/octet-stream", headers)?)?
            else {
                return Err("binary MIME lost its normal download behaviour".into());
            };
            assert_eq!(download.name, "report");
            assert_eq!(download.buffered_bytes(), Some([0, 255, 42].as_slice()));
        }
        Ok(())
    }
    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE and FOAFNAUT_TEST_STREAM_ENGINE to the native fixtures"]
    fn streamed_download_checks_redirect_then_publishes_only_complete_body() -> Result<()> {
        use std::io::{self, BufRead as _, BufReader, Write as _};
        use std::net::TcpListener;
        use std::thread;
        use std::time::SystemTime;

        let policy = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing policy engine")?;
        let codec =
            std::env::var_os("FOAFNAUT_TEST_STREAM_ENGINE").ok_or("missing codec engine")?;
        let engine = crate::engine::Engine::open(Path::new(&policy))?;
        let library = crate::engine::Library::open(Path::new(&codec))?;
        let binding = Http1Stream::load(&library)?;
        let mut session = engine.session()?;
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let address = listener.local_addr()?;
        let worker = SocketWorker::launch_fixture(address)?;
        let peer = thread::spawn(move || -> io::Result<()> {
            const REPLIES: [(&str, &[u8]); 6] = [
                ("/start", b"HTTP/1.1 302 Found\r\nLocation: /attachment\r\nSet-Cookie: gate=one; Path=/attachment; HttpOnly\r\nContent-Disposition: attachment; filename=wrong.bin\r\nContent-Length: 4000\r\n\r\n"),
                ("/attachment", b"HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nContent-Disposition: attachment; filename=out.bin\r\nContent-Length: 4\r\n\r\n\0\xff\0*"),
                ("/truncated", b"HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\nContent-Disposition: attachment; filename=partial.bin\r\nContent-Length: 4\r\n\r\nx"),
                ("/missing", b"HTTP/1.1 404 Not Found\r\nContent-Type: text/html\r\nContent-Disposition: attachment; filename=refused.bin\r\nContent-Length: 7\r\n\r\nmissing"),
                ("/ambiguous", b"HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nContent-Disposition: inline\r\ncontent-disposition: attachment; filename=ambiguous.bin\r\nContent-Length: 4\r\n\r\nbody"),
                ("/oversize", b"HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\nContent-Length: 16777217\r\n\r\n"),
            ];
            for (path, reply) in REPLIES {
                let (mut socket, _) = listener.accept()?;
                socket.set_read_timeout(Some(Duration::from_secs(3)))?;
                let mut reader = BufReader::new(&mut socket);
                let mut line = String::new();
                reader.read_line(&mut line)?;
                assert_eq!(line, format!("GET {path} HTTP/1.1\r\n"));
                let mut cookie = None;
                while line != "\r\n" {
                    line.clear();
                    if reader.read_line(&mut line)? == 0 {
                        return Err(io::Error::other("incomplete fixture request"));
                    }
                    if let Some((name, value)) = line.split_once(':')
                        && name.eq_ignore_ascii_case("cookie")
                    {
                        cookie = Some(value.trim().to_owned());
                    }
                }
                assert_eq!(
                    cookie.as_deref(),
                    (path == "/attachment").then_some("gate=one")
                );
                socket.set_write_timeout(Some(Duration::from_secs(3)))?;
                socket.write_all(reply)?;
                if path == "/oversize" {
                    let block = [17_u8; 64 * 1024];
                    for _ in 0..MAX_DOCUMENT.div_ceil(block.len()) {
                        socket.write_all(&block)?;
                    }
                    socket.write_all(&[17])?;
                }
            }
            Ok(())
        });

        let nonce = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)?
            .as_nanos();
        let directory =
            std::env::temp_dir().join(format!("foafnaut-stream-{}-{nonce}", std::process::id()));
        let url = |path: &str| format!("http://93.184.216.34:{}{path}", address.port());
        let checked = (|| -> Result<()> {
            let Navigation::Download(download) = pollster::block_on(stream_navigation(
                &mut session,
                &binding,
                &worker,
                NavigationRequest::get(&url("/start"), ""),
                false,
                Some(&directory),
            ))?
            else {
                return Err("the attachment was treated as a document".into());
            };
            assert_eq!(download.url, url("/attachment"));
            assert_eq!(download.name, "out.bin");
            assert_eq!(download.buffered_bytes(), None);
            assert!(!directory.join("out.bin").exists());
            assert!(!directory.join("wrong.bin").exists());
            assert_eq!(std::fs::read_dir(&directory)?.count(), 1);
            std::fs::write(directory.join("out.bin"), b"existing")?;
            assert_eq!(download.save()?, directory.join("out (1).bin"));
            assert_eq!(std::fs::read(directory.join("out.bin"))?, b"existing");
            assert_eq!(
                std::fs::read(directory.join("out (1).bin"))?,
                [0, 255, 0, 42]
            );
            assert_eq!(std::fs::read_dir(&directory)?.count(), 2);
            let Navigation::Download(failed) = pollster::block_on(stream_navigation(
                &mut session,
                &binding,
                &worker,
                NavigationRequest::get(&url("/truncated"), ""),
                false,
                Some(&directory),
            ))?
            else {
                return Err("the incomplete attachment lost its download outcome".into());
            };
            assert_eq!(failed.name, "partial.bin");
            assert_eq!(failed.url, url("/truncated"));
            assert_eq!(std::fs::read_dir(&directory)?.count(), 2);
            assert!(failed.save().unwrap_err().to_string().contains("truncated"));
            assert_eq!(std::fs::read_dir(&directory)?.count(), 2);
            let Navigation::Page(missing) = pollster::block_on(stream_navigation(
                &mut session,
                &binding,
                &worker,
                NavigationRequest::get(&url("/missing"), ""),
                false,
                Some(&directory),
            ))?
            else {
                return Err("the HTTP error page was treated as an attachment".into());
            };
            assert_eq!(missing.bytes, b"missing");
            let Navigation::Page(ambiguous) = pollster::block_on(stream_navigation(
                &mut session,
                &binding,
                &worker,
                NavigationRequest::get(&url("/ambiguous"), ""),
                false,
                Some(&directory),
            ))?
            else {
                return Err("ambiguous disposition was used to download streamed HTML".into());
            };
            assert_eq!(ambiguous.bytes, b"body");
            assert_eq!(std::fs::read_dir(&directory)?.count(), 2);
            let Navigation::Download(too_big) = pollster::block_on(stream_navigation(
                &mut session,
                &binding,
                &worker,
                NavigationRequest::get(&url("/oversize"), ""),
                false,
                Some(&directory),
            ))?
            else {
                return Err("the oversized attachment lost its download outcome".into());
            };
            assert_eq!(too_big.name, "oversize");
            assert_eq!(too_big.url, url("/oversize"));
            assert!(
                too_big
                    .save()
                    .unwrap_err()
                    .to_string()
                    .contains("bodyLimit")
            );
            assert_eq!(std::fs::read_dir(&directory)?.count(), 2);
            Ok(())
        })();
        if directory.exists() {
            std::fs::remove_dir_all(&directory)?;
        }
        checked?;
        peer.join()
            .map_err(|_| io::Error::other("fixture peer panicked"))??;
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE and FOAFNAUT_TEST_STREAM_ENGINE to the native fixtures"]
    fn packaged_streamed_download_staging_failure_stays_a_download() -> Result<()> {
        use std::io::{self, BufRead as _, BufReader, Write as _};
        use std::net::TcpListener;
        use std::thread;
        use std::time::SystemTime;

        let policy = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing policy engine")?;
        let codec =
            std::env::var_os("FOAFNAUT_TEST_STREAM_ENGINE").ok_or("missing codec engine")?;
        let engine = crate::engine::Engine::open(Path::new(&policy))?;
        let library = crate::engine::Library::open(Path::new(&codec))?;
        let binding = Http1Stream::load(&library)?;
        let mut session = engine.session()?;
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let address = listener.local_addr()?;
        let worker = SocketWorker::launch_fixture(address)?;
        let peer = thread::spawn(move || -> io::Result<()> {
            let (mut socket, _) = listener.accept()?;
            socket.set_read_timeout(Some(Duration::from_secs(3)))?;
            let mut reader = BufReader::new(&mut socket);
            let mut line = String::new();
            reader.read_line(&mut line)?;
            assert_eq!(line, "GET /attachment HTTP/1.1\r\n");
            while line != "\r\n" {
                line.clear();
                if reader.read_line(&mut line)? == 0 {
                    return Err(io::Error::other("incomplete fixture request"));
                }
            }
            socket.set_write_timeout(Some(Duration::from_secs(3)))?;
            socket.write_all(b"HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\nContent-Disposition: attachment; filename=data.bin\r\nContent-Length: 4\r\n\r\n\0\xff\0*")
        });

        let nonce = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)?
            .as_nanos();
        let directory = std::env::temp_dir().join(format!(
            "foafnaut-staging-failure-{}-{nonce}",
            std::process::id()
        ));
        std::fs::create_dir(&directory)?;
        let existing = directory.join("data.bin");
        let blocked = existing.join("not-a-directory");
        let url = format!("http://93.184.216.34:{}/attachment", address.port());
        let checked = (|| -> Result<()> {
            std::fs::write(&existing, b"existing")?;
            let Navigation::Download(download) = pollster::block_on(stream_navigation(
                &mut session,
                &binding,
                &worker,
                NavigationRequest::get(&url, ""),
                false,
                Some(&blocked),
            ))?
            else {
                return Err("the attachment was treated as a document".into());
            };
            assert_eq!(download.url, url);
            assert_eq!(download.name, "data.bin");
            assert_eq!(download.buffered_bytes(), None);
            assert_eq!(
                download.save().unwrap_err().kind(),
                io::ErrorKind::NotADirectory
            );
            assert_eq!(std::fs::read(&existing)?, b"existing");
            assert_eq!(std::fs::read_dir(&directory)?.count(), 1);
            Ok(())
        })();
        std::fs::remove_dir_all(&directory)?;
        checked?;
        peer.join()
            .map_err(|_| io::Error::other("fixture peer panicked"))??;
        Ok(())
    }
}
