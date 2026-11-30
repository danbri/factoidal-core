use std::sync::OnceLock;
use std::time::{Duration, Instant};

use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::download::{Download, Navigation};
use crate::engine::Session;
use crate::socket_http1::{self, ByteStream, SocketWorker};
use crate::tls::TlsStream;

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
}

struct Transfer {
    fetched: Fetched,
    head: Value,
    done: Value,
}

pub async fn navigation(
    session: &mut Session<'_>,
    url: &str,
    initiator: &str,
    background: bool,
) -> Result<Navigation<Fetched>> {
    let transfer = fetch(
        session,
        "navigation",
        json!({"url":url,"method":"GET","initiator":initiator}),
        MAX_DOCUMENT,
        Instant::now() + NAVIGATION_TIMEOUT,
        background,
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
    match done["statusClass"].as_str() {
        Some("ok") => {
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
            let decision = session.call(
                "",
                &json!({"op":"download","url":fetched.url,"contentType":fetched.content_type,"disposition":disposition}),
                [1, 1],
            )?;
            match serde_json::from_value(decision)? {
                DownloadDecision::Show => Ok(Navigation::Page(fetched)),
                DownloadDecision::Save { name } => Ok(Navigation::Download(Download {
                    name,
                    url: fetched.url,
                    bytes: fetched.bytes,
                })),
            }
        }
        Some("error-page") => Ok(Navigation::Page(fetched)),
        _ => Err("the engine did not admit the navigation response".into()),
    }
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
    let mut answer = session.call("", &start, [1, 1])?;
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
            return Ok(Transfer {
                fetched: Fetched {
                    url: url.to_owned(),
                    content_type: content_type.to_owned(),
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
        (head, bytes) = result.unwrap_or_else(|_| {
            // Send the failure back to the engine that issued this effect.
            let failure = if wire["resolve"] == true {
                json!({"id":id,"addresses":[]})
            } else {
                json!({"id":id,"status":0})
            };
            (failure, Vec::new())
        });
        answer = session.call(
            "",
            &json!({"op":operation,"action":"answer","id":id,"answer":head}),
            [1, 1],
        )?;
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
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_download_decision_distinguishes_page_attachment_and_error() -> Result<()> {
        let path = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = crate::engine::Engine::open(Path::new(&path))?;
        let mut session = engine.session()?;
        let response = |status: &str, disposition: &str| Transfer {
            fetched: Fetched {
                url: "https://example.net/report".into(),
                content_type: "text/html".into(),
                bytes: vec![0, 255, 42],
            },
            head: json!({"headers":[["content-disposition",disposition]]}),
            done: json!({"statusClass":status}),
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
        assert_eq!(download.bytes, [0, 255, 42]);
        assert!(matches!(
            classify_navigation(&mut session, response("error-page", attachment))?,
            Navigation::Page(_)
        ));
        Ok(())
    }
}
