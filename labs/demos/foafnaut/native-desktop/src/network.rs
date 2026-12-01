use std::sync::OnceLock;
use std::time::{Duration, Instant};

use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::download::{Download, DownloadWriter, Navigation};
use crate::engine::Session;
use crate::http1::stream::Http1Stream;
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
}

struct Transfer {
    fetched: Fetched,
    head: Value,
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
    if allow_download && let Ok(binding) = session.http1_stream() {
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
    classify_navigation(session, transfer)
}

fn classify_navigation(
    session: &mut Session<'_>,
    transfer: Transfer,
) -> Result<Navigation<Fetched>> {
    let Transfer {
        fetched,
        head,
        done,
    } = transfer;
    let disposition = head["headers"]
        .as_array()
        .and_then(|headers| {
            headers.iter().find_map(|field| {
                (field[0] == "content-disposition")
                    .then(|| field[1].as_str())
                    .flatten()
            })
        })
        .unwrap_or_default();
    match download_decision(session, &done, disposition)? {
        DownloadDecision::Show => Ok(Navigation::Page(fetched)),
        DownloadDecision::Save { name } => Ok(Navigation::Download(Download::buffered(
            name,
            fetched.url,
            fetched.bytes,
        ))),
    }
}

fn download_decision(
    session: &mut Session<'_>,
    done: &Value,
    disposition: &str,
) -> Result<DownloadDecision> {
    match done["statusClass"].as_str() {
        Some("ok") => Ok(serde_json::from_value(session.call(
            "",
            &json!({"op":"download","url":done["url"],"contentType":done["type"],"disposition":disposition}),
            [1, 1],
        )?)?),
        Some("error-page") => Ok(DownloadDecision::Show),
        _ => Err("the engine did not admit the navigation response".into()),
    }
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
            return classify_navigation(
                session,
                Transfer {
                    fetched: inline,
                    head: Value::Null,
                    done: done.clone(),
                },
            );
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
                answer = navigation_answer(session, id, head)?;
            }
            Ok(socket_http1::StreamStart::Head { response, body }) => {
                let disposition = response
                    .headers
                    .iter()
                    .find_map(|(name, value)| {
                        (name == "content-disposition").then_some(value.as_str())
                    })
                    .unwrap_or_default();
                answer = navigation_answer(
                    session,
                    id,
                    json!({
                        "id":response.id,"status":response.status,"statusText":response.status_text,"headers":response.headers,
                    }),
                )?;
                if let Some(done) = answer.get("done") {
                    let decision = download_decision(session, done, disposition)?;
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
                answer = navigation_answer(session, id, failure)?;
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

fn navigation_answer(session: &mut Session<'_>, id: u64, head: Value) -> Result<Value> {
    session.call_network(json!({"op":"navigation","action":"answer","id":id,"answer":head}))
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
            while let Some(chunk) = body.chunk().await? {
                if let Err(error) = writer.chunk(&chunk) {
                    return Ok(Navigation::Download(writer.fail(error)));
                }
            }
            Ok(Navigation::Download(writer.finish()))
        }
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

async fn fetch(
    session: &mut Session<'_>,
    operation: &str,
    mut start: Value,
    body_limit: usize,
    deadline: Instant,
    background: bool,
    worker: fn() -> Result<&'static SocketWorker>,
) -> Result<Transfer> {
    start["op"] = json!(operation);
    start["action"] = json!("start");
    let mut answer = session.call_network(start)?;
    let mut bytes = Vec::new();
    let mut head = Value::Null;
    let mut binding = None;
    for _ in 0..MAX_STEPS {
        if let Some(done) = answer.get_mut("done").map(Value::take) {
            let url = done["url"].as_str().ok_or("transfer result has no URL")?;
            let content_type = done["type"].as_str().unwrap_or_default();
            if let Some(encoded) = done["bodyBase64"].as_str() {
                if encoded.len() > body_limit.div_ceil(3) * 4 {
                    return Err("inline resource exceeds the byte limit".into());
                }
                bytes = STANDARD.decode(encoded)?;
                if bytes.len() > body_limit {
                    return Err("inline resource exceeds the byte limit".into());
                }
            }
            let headers = head
                .get("headers")
                .cloned()
                .map(serde_json::from_value)
                .transpose()?
                .unwrap_or_default();
            return Ok(Transfer {
                fetched: Fetched {
                    url: url.to_owned(),
                    content_type: content_type.to_owned(),
                    headers,
                    bytes,
                },
                head,
                done,
            });
        }
        if let Some(reason) = answer["fail"].as_str() {
            return Err(reason.to_owned().into());
        }
        let id = answer["id"].as_u64().ok_or("transfer result has no ID")?;
        if Instant::now() >= deadline {
            break;
        }
        let wire = &answer["wire"];
        // The transport binding is needed only when Lean emits a network effect.
        let result = async {
            let binding = match binding {
                Some(binding) => binding,
                None => *binding.insert(session.http1()?),
            };
            socket_http1::complete_wire(&binding, worker()?, wire, body_limit, deadline, background)
                .await
        }
        .await;
        (head, bytes) = result.unwrap_or_else(|_| {
            // Send the failure back to the engine that issued this effect.
            let failure = if wire["resolve"] == true {
                json!({"id":id,"addresses":[]})
            } else {
                json!({"id":id,"status":0})
            };
            (failure, Vec::new())
        });
        answer = session
            .call_network(json!({"op":operation,"action":"answer","id":id,"answer":head}))?;
    }
    if let Some(id) = answer["id"].as_u64() {
        session.call(
            "",
            &json!({"op":operation,"action":"cancel","id":id}),
            [1, 1],
        )?;
    }
    Err("transfer exceeded the host time or step limit".into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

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
        let response = |status: &str, disposition: &str| Transfer {
            fetched: Fetched {
                url: "https://example.net/report".into(),
                content_type: "text/html".into(),
                headers: Vec::new(),
                bytes: vec![0, 255, 42],
            },
            head: json!({"headers":[["content-disposition",disposition]]}),
            done: json!({"statusClass":status,"url":"https://example.net/report","type":"text/html"}),
        };
        assert!(matches!(
            classify_navigation(&mut session, response("ok", ""))?,
            Navigation::Page(_)
        ));
        let attachment = "attachment; filename=\"../../report.html\"";
        let Navigation::Download(download) =
            classify_navigation(&mut session, response("ok", attachment))?
        else {
            return Err("the page-like attachment was admitted as a document".into());
        };
        assert_eq!(download.name, "_.._report.html");
        assert_eq!(download.buffered_bytes(), Some([0, 255, 42].as_slice()));
        assert!(matches!(
            classify_navigation(&mut session, response("error-page", attachment))?,
            Navigation::Page(_)
        ));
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
            const REPLIES: [(&str, &[u8]); 5] = [
                ("/start", b"HTTP/1.1 302 Found\r\nLocation: /attachment\r\nSet-Cookie: gate=one; Path=/attachment; HttpOnly\r\nContent-Disposition: attachment; filename=wrong.bin\r\nContent-Length: 4000\r\n\r\n"),
                ("/attachment", b"HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nContent-Disposition: attachment; filename=out.bin\r\nContent-Length: 4\r\n\r\n\0\xff\0*"),
                ("/truncated", b"HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\nContent-Disposition: attachment; filename=partial.bin\r\nContent-Length: 4\r\n\r\nx"),
                ("/missing", b"HTTP/1.1 404 Not Found\r\nContent-Type: text/html\r\nContent-Disposition: attachment; filename=refused.bin\r\nContent-Length: 7\r\n\r\nmissing"),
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
            download.save()?;
            assert_eq!(std::fs::read(directory.join("out.bin"))?, b"existing");
            assert_eq!(
                std::fs::read(directory.join("out (1).bin"))?,
                [0, 255, 0, 42]
            );
            assert_eq!(std::fs::read_dir(&directory)?.count(), 2);
            let failed = pollster::block_on(stream_navigation(
                &mut session,
                &binding,
                &worker,
                NavigationRequest::get(&url("/truncated"), ""),
                false,
                Some(&directory),
            ));
            assert!(
                failed
                    .err()
                    .is_some_and(|e| e.to_string().contains("truncated"))
            );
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
            let too_big = pollster::block_on(stream_navigation(
                &mut session,
                &binding,
                &worker,
                NavigationRequest::get(&url("/oversize"), ""),
                false,
                Some(&directory),
            ));
            assert!(
                too_big
                    .err()
                    .is_some_and(|e| e.to_string().contains("bodyLimit"))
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
