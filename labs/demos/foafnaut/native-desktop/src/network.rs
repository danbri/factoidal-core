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

fn transfer_worker() -> Result<&'static SocketWorker> {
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

pub struct Fetched {
    pub url: String,
    pub content_type: String,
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

pub async fn navigation(
    session: &mut Session<'_>,
    url: &str,
    initiator: &str,
    background: bool,
    allow_download: bool,
) -> Result<Navigation<Fetched>> {
    if allow_download && let Ok(binding) = session.http1_stream() {
        return stream_navigation(
            session,
            &binding,
            transfer_worker()?,
            url,
            initiator,
            background,
            None,
        )
        .await;
    }
    let transfer = fetch(
        session,
        "navigation",
        json!({"url":url,"method":"GET","initiator":initiator}),
        MAX_DOCUMENT,
        Instant::now() + NAVIGATION_TIMEOUT,
        background,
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
    url: &str,
    initiator: &str,
    background: bool,
    directory: Option<&Path>,
) -> Result<Navigation<Fetched>> {
    let deadline = Instant::now() + NAVIGATION_TIMEOUT;
    let mut answer = session.call_network(json!({
        "op":"navigation","action":"start","url":url,"method":"GET","initiator":initiator
    }))?;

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
                answer = transfer_answer(session, "navigation", id, head)?;
            }
            Ok(socket_http1::StreamStart::Head { response, body }) => {
                let head = json!({
                    "id":response.id,"status":response.status,"statusText":response.status_text,"headers":response.headers,
                });
                answer = transfer_answer(session, "navigation", id, head)?;
                if let Some(done) = answer.get("done") {
                    let decision = download_decision(done)?;
                    return finish_stream(body, done, decision, directory).await;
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
                answer = transfer_answer(session, "navigation", id, failure)?;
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
    head: Value,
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
    )
    .await
    .map(|transfer| transfer.fetched)
}

async fn fetch(
    session: &mut Session<'_>,
    operation: &str,
    mut start: Value,
    body_limit: usize,
    deadline: Instant,
    background: bool,
) -> Result<Transfer> {
    start["op"] = json!(operation);
    start["action"] = json!("start");
    let mut answer = session.call_network(start)?;
    let mut bytes = Vec::new();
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
            return Ok(Transfer {
                fetched: Fetched {
                    url: url.to_owned(),
                    content_type: content_type.to_owned(),
                    bytes,
                },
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
            socket_http1::complete_wire(
                &binding,
                transfer_worker()?,
                wire,
                body_limit,
                deadline,
                background,
            )
            .await
        }
        .await;
        let (head, received) = result.unwrap_or_else(|_| {
            // Send the failure back to the engine that issued this effect.
            let failure = if wire["resolve"] == true {
                json!({"id":id,"addresses":[]})
            } else {
                json!({"id":id,"status":0})
            };
            (failure, Vec::new())
        });
        bytes = received;
        answer = transfer_answer(session, operation, id, head)?;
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
                    json!({"addresses":["93.184.216.34"]}),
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
                    json!({"status":status,"headers":headers}),
                )?;
                let done = answer
                    .get_mut("done")
                    .map(Value::take)
                    .ok_or("missing final navigation reply")?;
                Ok(Transfer {
                    fetched: Fetched {
                        url: URL.into(),
                        content_type: content_type.into(),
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
                &url("/start"),
                "",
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
                &url("/truncated"),
                "",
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
                &url("/missing"),
                "",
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
                &url("/ambiguous"),
                "",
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
                &url("/oversize"),
                "",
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
                &url,
                "",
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
