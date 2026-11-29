// The native transport executes one wire returned by Lean. It never follows redirects.
use std::net::{IpAddr, ToSocketAddrs};
use std::time::{Duration, Instant};

use base64::{Engine as _, engine::general_purpose::STANDARD};
use curl::easy::{Easy, List};
use serde::Deserialize;
use serde_json::{Value, json};
use url::{Host, Url};

use crate::engine::Session;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const MAX_HEADERS: usize = 64 * 1024;
const MAX_DOCUMENT: usize = 16 * 1024 * 1024;
const NAVIGATION_TIMEOUT: Duration = Duration::from_secs(10);
const MAX_STEPS: usize = 64;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Wire {
    id: u64,
    method: String,
    url: String,
    headers: Vec<(String, String)>,
    #[serde(default)]
    resolve: bool,
    address: Option<IpAddr>,
    port: Option<u16>,
    #[serde(default)]
    tor: bool,
}

#[derive(Default)]
struct Response {
    headers: Vec<(String, String)>,
    body: Vec<u8>,
    status: u32,
}

impl Wire {
    fn answer(&self, timeout: Duration, body_limit: usize) -> Result<(Value, Vec<u8>)> {
        if self.tor || (!self.resolve && self.method != "GET") {
            return Err("this transport supports direct GET wires".into());
        }
        let url = Url::parse(&self.url)?;
        if !matches!(url.scheme(), "http" | "https")
            || !url.username().is_empty()
            || url.password().is_some()
        {
            return Err("unsupported HTTP transport URL".into());
        }
        let port = url.port_or_known_default().ok_or("missing URL port")?;
        let host = url.host().ok_or("missing URL host")?;
        if self.resolve {
            let addresses: Vec<String> = match host {
                Host::Domain(domain) => (domain, port)
                    .to_socket_addrs()?
                    .take(256)
                    .map(|addr| addr.ip().to_string())
                    .collect(),
                Host::Ipv4(addr) => vec![addr.to_string()],
                Host::Ipv6(addr) => vec![addr.to_string()],
            };
            return Ok((json!({"id":self.id,"addresses":addresses}), Vec::new()));
        }
        // A numeric URL needs no DNS. For a name, Lean must supply its pin.
        let address = match (host, self.address, self.port) {
            (_, Some(address), Some(wire_port)) if wire_port == port => address,
            (Host::Ipv4(ip), None, None) => IpAddr::V4(ip),
            (Host::Ipv6(ip), None, None) => IpAddr::V6(ip),
            _ => return Err("wire has no matching Lean-selected endpoint".into()),
        };
        let response = self.request(&url, address, port, timeout, body_limit)?;
        Ok((
            json!({"id":self.id,"status":response.status,"headers":response.headers}),
            response.body,
        ))
    }

    fn request(
        &self,
        url: &Url,
        address: IpAddr,
        port: u16,
        timeout: Duration,
        body_limit: usize,
    ) -> Result<Response> {
        let mut client = Easy::new();
        client.url(url.as_str())?;
        client.proxy("")?;
        client.follow_location(false)?;
        client.ssl_verify_peer(true)?;
        client.ssl_verify_host(true)?;
        client.timeout(timeout)?;
        client.accept_encoding("")?;
        client.path_as_is(true)?;
        // This handle performs exactly one wire. Pin every connection it could
        // open to the selected socket, leaving the URL authority for HTTP and TLS.
        let mut endpoints = List::new();
        endpoints.append(&format!("::{}", std::net::SocketAddr::new(address, port)))?;
        client.connect_to(endpoints)?;

        let mut headers = List::new();
        for (name, value) in &self.headers {
            if name.is_empty()
                || name
                    .bytes()
                    .any(|b| !b.is_ascii_alphanumeric() && b != b'-')
                || name.eq_ignore_ascii_case("host")
                || value.bytes().any(|b| b == b'\r' || b == b'\n' || b == 0)
            {
                return Err("invalid transport header".into());
            }
            if value.is_empty() {
                headers.append(&format!("{name};"))?;
            } else {
                headers.append(&format!("{name}: {value}"))?;
            }
        }
        client.http_headers(headers)?;

        let mut response = Response::default();
        let mut header_bytes = 0;
        let mut in_headers = false;
        {
            let mut transfer = client.transfer();
            transfer.header_function(|line| {
                header_bytes += line.len();
                if header_bytes > MAX_HEADERS {
                    return false;
                }
                if line.starts_with(b"HTTP/") {
                    response.headers.clear();
                    in_headers = true;
                } else if line == b"\r\n" || line == b"\n" {
                    in_headers = false;
                } else if in_headers {
                    // Preserve HTTP field octets in the engine's string representation.
                    let text: String = line.iter().copied().map(char::from).collect();
                    if let Some((name, value)) = text.split_once(':') {
                        response.headers.push((
                            name.to_ascii_lowercase(),
                            value.trim_matches([' ', '\t', '\r', '\n']).to_owned(),
                        ));
                    }
                }
                true
            })?;
            transfer.write_function(|bytes| {
                if bytes.len() > body_limit - response.body.len() {
                    return Ok(0);
                }
                response.body.extend_from_slice(bytes);
                Ok(bytes.len())
            })?;
            transfer.perform()?;
        }
        response.status = client.response_code()?;
        Ok(response)
    }
}

pub struct Fetched {
    pub url: String,
    pub content_type: String,
    pub bytes: Vec<u8>,
}

pub fn navigation(session: &mut Session<'_>, url: &str, initiator: &str) -> Result<Fetched> {
    fetch(
        session,
        "navigation",
        json!({"url":url,"method":"GET","initiator":initiator}),
        MAX_DOCUMENT,
        Instant::now() + NAVIGATION_TIMEOUT,
    )
}

pub fn subresource(
    session: &mut Session<'_>,
    kind: &str,
    url: &str,
    document_url: &str,
    limit: usize,
    deadline: Instant,
) -> Result<Fetched> {
    fetch(
        session,
        "subresource",
        json!({"kind":kind,"url":url,"documentURL":document_url}),
        limit,
        deadline,
    )
}

fn fetch(
    session: &mut Session<'_>,
    operation: &str,
    mut start: Value,
    body_limit: usize,
    deadline: Instant,
) -> Result<Fetched> {
    start["op"] = json!(operation);
    start["action"] = json!("start");
    let mut answer = session.call("", &start, [1, 1])?;
    let mut bytes = Vec::new();
    let mut head = Value::Null;
    for _ in 0..MAX_STEPS {
        if let Some(done) = answer.get("done") {
            let url = done["url"].as_str().ok_or("transfer result has no URL")?;
            let content_type = done["type"].as_str().unwrap_or_default();
            if operation == "navigation" {
                if done["statusClass"] != "ok" && done["statusClass"] != "error-page" {
                    return Err(
                        "the engine did not classify the navigation as a page response".into(),
                    );
                }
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
                    &json!({"op":"download","url":url,"contentType":content_type,"disposition":disposition}),
                    [1, 1],
                )?;
                if decision["action"] != "show" {
                    return Err("the engine requested a download".into());
                }
            }
            if let Some(encoded) = done["bodyBase64"].as_str() {
                if encoded.len() > body_limit.div_ceil(3) * 4 {
                    return Err("inline resource exceeds the byte limit".into());
                }
                bytes = STANDARD.decode(encoded)?;
                if bytes.len() > body_limit {
                    return Err("inline resource exceeds the byte limit".into());
                }
            }
            return Ok(Fetched {
                url: url.to_owned(),
                content_type: content_type.to_owned(),
                bytes,
            });
        }
        if let Some(reason) = answer["fail"].as_str() {
            return Err(reason.to_owned().into());
        }
        let id = answer["id"].as_u64().ok_or("transfer result has no ID")?;
        let wire = Wire::deserialize(&answer["wire"])?;
        let timeout = deadline.saturating_duration_since(Instant::now());
        if timeout.is_zero() {
            break;
        }
        // A failed transfer is a network failure answer, not a new routing decision.
        (head, bytes) = wire
            .answer(timeout, body_limit)
            .unwrap_or_else(|_| (json!({"id":wire.id,"status":0}), Vec::new()));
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
    use std::io::{BufRead, BufReader, Write};
    use std::net::TcpListener;
    use std::thread;

    use super::*;

    #[test]
    fn transport_pins_the_socket_and_returns_the_redirect() -> Result<()> {
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let port = listener.local_addr()?.port();
        let server = thread::spawn(move || {
            let (mut socket, _) = listener.accept().unwrap();
            socket
                .set_read_timeout(Some(Duration::from_secs(2)))
                .unwrap();
            let mut input = BufReader::new(&socket);
            let mut request = String::new();
            loop {
                let mut line = String::new();
                if input.read_line(&mut line).unwrap() == 0 || line == "\r\n" {
                    break;
                }
                request.push_str(&line);
            }
            assert!(request.starts_with("GET /start HTTP/"));
            assert!(
                request
                    .to_ascii_lowercase()
                    .contains(&format!("host: foafnaut.invalid:{port}\r\n"))
            );
            socket.write_all(b"HTTP/1.1 302 Found\r\nLocation: /next\r\nContent-Length: 6\r\nConnection: close\r\n\r\nreturn").unwrap();
        });

        let wire = Wire {
            id: 41,
            method: "GET".into(),
            url: format!("http://foafnaut.invalid:{port}/start"),
            headers: vec![],
            resolve: false,
            address: Some("127.0.0.1".parse()?),
            port: Some(port),
            tor: false,
        };
        let (head, body) = wire.answer(Duration::from_secs(2), 16)?;
        assert_eq!(
            head,
            json!({"id":41,"status":302,"headers":[
                ["location","/next"],["content-length","6"],["connection","close"]
            ]})
        );
        assert_eq!(body, b"return");
        server.join().unwrap();
        Ok(())
    }

    #[test]
    fn transport_rejects_wires_without_an_approved_socket() -> Result<()> {
        let mut wire = Wire::deserialize(json!({
            "id":7,"method":"GET","url":"https://foafnaut.invalid/","headers":[]
        }))?;
        assert!(wire.answer(Duration::from_secs(1), 16).is_err());
        wire.address = Some("127.0.0.1".parse()?);
        wire.port = Some(80);
        assert!(wire.answer(Duration::from_secs(1), 16).is_err());
        wire.tor = true;
        wire.port = Some(443);
        assert!(wire.answer(Duration::from_secs(1), 16).is_err());
        Ok(())
    }
}
