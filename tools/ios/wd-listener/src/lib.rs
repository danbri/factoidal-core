//! The HTTP listener of the iPhone test app's WebDriver endpoint (stage 1 of
//! https://github.com/danbri/factoidal-core/issues/1386; design record
//! `docs/designissues/2026-12-03-remote-debugging-for-bubblepopview.md`, sections 4 to 6).
//!
//! Rust standard library only. The listener binds exactly the one `SocketAddrV4` that the caller
//! gives (never the unspecified address 0.0.0.0), accepts one connection at a time, reads one
//! HTTP/1.1 request, answers with `Connection: close` and closes the connection.
//!
//! Limits (`Limits::default`): a request head of at most 16 KiB; a `Content-Length` body of at
//! most 1 MiB; no chunked body (`Transfer-Encoding` is refused); read and write timeouts of 5 s.
//! Over a limit, on a malformed request or on a read timeout: answer 400 and close, and the request
//! does not go to the engine.
//!
//! The listener decides nothing about access: every request that parses goes to the caller
//! (the engine's Lean gate decides). The listener thread never calls the engine: it puts the
//! request on a channel (`Listener::try_next`) and waits for the answer (`Pending::answer`) for at
//! most 30 s, then answers 503.

use std::io::{self, Read, Write};
use std::net::{Ipv4Addr, SocketAddrV4, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::Duration;

/// The limits of one request. `Default` gives the values of the design.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Bytes of the request line and headers, with the blank line that ends them.
    pub head_max: usize,
    /// Bytes of the body (`Content-Length`).
    pub body_max: usize,
    /// Read and write timeout of the connection.
    pub io_timeout: Duration,
    /// The longest wait for the caller's answer; then 503.
    pub answer_timeout: Duration,
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            head_max: 16 * 1024,
            body_max: 1024 * 1024,
            io_timeout: Duration::from_secs(5),
            answer_timeout: Duration::from_secs(30),
        }
    }
}

/// One request that parsed, as the listener gives it to the caller.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    pub method: String,
    /// The request target as sent (path and query, no decoding).
    pub target: String,
    pub host: Option<String>,
    pub origin: Option<String>,
    /// `peer.ip().to_string()` of the connection.
    pub peer: String,
    pub body: Vec<u8>,
}

/// The answer to one request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Answer {
    pub status: u16,
    pub content_type: String,
    pub body: Vec<u8>,
}

impl Answer {
    pub fn json(status: u16, body: impl Into<Vec<u8>>) -> Answer {
        Answer { status, content_type: "application/json; charset=utf-8".into(), body: body.into() }
    }
}

/// A request that waits for its answer. Dropping it without an answer gives the client 503.
pub struct Pending {
    pub request: Request,
    reply: Sender<Answer>,
}

impl Pending {
    /// Sends the answer to the listener thread. False when the listener no longer waits (its
    /// answer timeout passed).
    pub fn answer(self, answer: Answer) -> bool {
        self.reply.send(answer).is_ok()
    }
}

/// A running listener.
pub struct Listener {
    address: SocketAddrV4,
    requests: Receiver<Pending>,
    stop: Arc<AtomicBool>,
    thread: Option<JoinHandle<()>>,
}

/// Errors of `start`.
#[derive(Debug)]
pub enum StartError {
    /// The address is 0.0.0.0: the listener binds one interface only.
    Unspecified,
    Io(io::Error),
}

impl std::fmt::Display for StartError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StartError::Unspecified => write!(f, "the listener does not bind 0.0.0.0"),
            StartError::Io(e) => write!(f, "{e}"),
        }
    }
}

/// Binds `address` and starts the listener thread. Port 0 binds a free port (tests); `address()`
/// gives the port that was bound.
pub fn start(address: SocketAddrV4, limits: Limits) -> Result<Listener, StartError> {
    if address.ip().is_unspecified() {
        return Err(StartError::Unspecified);
    }
    let socket = TcpListener::bind(address).map_err(StartError::Io)?;
    let bound = match socket.local_addr().map_err(StartError::Io)? {
        std::net::SocketAddr::V4(v4) => v4,
        std::net::SocketAddr::V6(_) => return Err(StartError::Unspecified),
    };
    // Non-blocking accept, so that `stop` ends the thread with no connection.
    socket.set_nonblocking(true).map_err(StartError::Io)?;
    let (sender, requests) = mpsc::channel();
    let stop = Arc::new(AtomicBool::new(false));
    let flag = stop.clone();
    let thread = thread::Builder::new()
        .name("bubblepop-webdriver".into())
        .spawn(move || serve(socket, sender, flag, limits))
        .map_err(StartError::Io)?;
    Ok(Listener { address: bound, requests, stop, thread: Some(thread) })
}

impl Listener {
    pub fn address(&self) -> SocketAddrV4 {
        self.address
    }

    /// The next request that waits for an answer, if there is one. Does not wait.
    pub fn try_next(&self) -> Option<Pending> {
        self.requests.try_recv().ok()
    }

    /// The next request, waiting at most `timeout` (tests).
    pub fn next_timeout(&self, timeout: Duration) -> Option<Pending> {
        self.requests.recv_timeout(timeout).ok()
    }

    /// Stops the thread and closes the socket.
    pub fn stop(mut self) {
        self.halt();
    }

    fn halt(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

impl Drop for Listener {
    fn drop(&mut self) {
        self.halt();
    }
}

fn serve(socket: TcpListener, sender: Sender<Pending>, stop: Arc<AtomicBool>, limits: Limits) {
    // The loop ends on an outside event: `stop` set by the owner of the Listener.
    while !stop.load(Ordering::SeqCst) {
        match socket.accept() {
            Ok((stream, peer)) => {
                let _ = handle(stream, peer.ip().to_string(), &sender, &limits);
            }
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => thread::sleep(Duration::from_millis(10)),
            Err(_) => thread::sleep(Duration::from_millis(10)),
        }
    }
}

fn handle(mut stream: TcpStream, peer: String, sender: &Sender<Pending>, limits: &Limits) -> io::Result<()> {
    stream.set_nonblocking(false)?;
    stream.set_read_timeout(Some(limits.io_timeout))?;
    stream.set_write_timeout(Some(limits.io_timeout))?;
    let answer = match read_request(&mut stream, peer, limits) {
        Err(reason) => Answer::json(400, format!("{{\"value\":{{\"error\":\"invalid argument\",\"message\":\"{reason}\"}}}}")),
        Ok(request) => {
            let (reply, wait) = mpsc::channel();
            if sender.send(Pending { request, reply }).is_err() {
                unavailable()
            } else {
                match wait.recv_timeout(limits.answer_timeout) {
                    Ok(answer) => answer,
                    Err(RecvTimeoutError::Timeout) | Err(RecvTimeoutError::Disconnected) => unavailable(),
                }
            }
        }
    };
    write_answer(&mut stream, &answer)?;
    let _ = stream.shutdown(std::net::Shutdown::Both);
    Ok(())
}

fn unavailable() -> Answer {
    Answer::json(503, "{\"value\":{\"error\":\"unknown error\",\"message\":\"no answer from the engine\"}}")
}

fn reason_phrase(status: u16) -> &'static str {
    match status {
        200 => "OK",
        400 => "Bad Request",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        500 => "Internal Server Error",
        503 => "Service Unavailable",
        _ => "Status",
    }
}

fn write_answer(stream: &mut TcpStream, answer: &Answer) -> io::Result<()> {
    let head = format!(
        "HTTP/1.1 {} {}\r\nContent-Type: {}\r\nContent-Length: {}\r\nCache-Control: no-cache\r\nConnection: close\r\n\r\n",
        answer.status,
        reason_phrase(answer.status),
        answer.content_type,
        answer.body.len()
    );
    stream.write_all(head.as_bytes())?;
    stream.write_all(&answer.body)?;
    stream.flush()
}

/// Reads and parses one request. The error text names the rule that refused it.
fn read_request(stream: &mut TcpStream, peer: String, limits: &Limits) -> Result<Request, &'static str> {
    let mut buffer: Vec<u8> = Vec::with_capacity(1024);
    let mut chunk = [0u8; 4096];
    let head_end = loop {
        if let Some(end) = find_head_end(&buffer) {
            break end;
        }
        if buffer.len() > limits.head_max {
            return Err("request head too large");
        }
        let n = stream.read(&mut chunk).map_err(|_| "read failed or timed out")?;
        if n == 0 {
            return Err("connection closed before the end of the head");
        }
        buffer.extend_from_slice(&chunk[..n]);
    };
    if head_end > limits.head_max {
        return Err("request head too large");
    }
    let head = std::str::from_utf8(&buffer[..head_end - 4]).map_err(|_| "request head is not UTF-8")?;
    let mut lines = head.split("\r\n");
    let request_line = lines.next().ok_or("no request line")?;
    let mut parts = request_line.split(' ');
    let method = parts.next().filter(|m| is_token(m)).ok_or("malformed method")?;
    let target = parts.next().filter(|t| !t.is_empty() && t.bytes().all(|b| b > 0x20 && b < 0x7f)).ok_or("malformed target")?;
    let version = parts.next().ok_or("no HTTP version")?;
    if parts.next().is_some() || version != "HTTP/1.1" {
        return Err("not an HTTP/1.1 request line");
    }
    let (mut host, mut origin, mut length) = (None, None, None::<usize>);
    for line in lines {
        let (name, value) = line.split_once(':').ok_or("malformed header line")?;
        if !is_token(name) {
            return Err("malformed header name");
        }
        let value = value.trim_matches(|c| c == ' ' || c == '\t');
        match name.to_ascii_lowercase().as_str() {
            "host" => {
                if host.replace(value.to_string()).is_some() {
                    return Err("two Host headers");
                }
            }
            "origin" => {
                if origin.replace(value.to_string()).is_some() {
                    return Err("two Origin headers");
                }
            }
            "content-length" => {
                if !value.bytes().all(|b| b.is_ascii_digit()) || value.is_empty() || value.len() > 9 {
                    return Err("malformed Content-Length");
                }
                let n: usize = value.parse().map_err(|_| "malformed Content-Length")?;
                if length.replace(n).is_some() {
                    return Err("two Content-Length headers");
                }
            }
            "transfer-encoding" => return Err("Transfer-Encoding is not accepted"),
            _ => {}
        }
    }
    let length = length.unwrap_or(0);
    if length > limits.body_max {
        return Err("request body too large");
    }
    let mut body = buffer[head_end..].to_vec();
    if body.len() > length {
        return Err("more bytes than Content-Length");
    }
    while body.len() < length {
        let want = (length - body.len()).min(chunk.len());
        let n = stream.read(&mut chunk[..want]).map_err(|_| "read failed or timed out")?;
        if n == 0 {
            return Err("connection closed before the end of the body");
        }
        body.extend_from_slice(&chunk[..n]);
    }
    Ok(Request {
        method: method.to_string(),
        target: target.to_string(),
        host,
        origin,
        peer,
        body,
    })
}

/// Index just after the first CRLF CRLF.
fn find_head_end(buffer: &[u8]) -> Option<usize> {
    buffer.windows(4).position(|w| w == b"\r\n\r\n").map(|i| i + 4)
}

/// An HTTP token (RFC 9110 section 5.6.2).
fn is_token(text: &str) -> bool {
    !text.is_empty()
        && text.bytes().all(|b| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&b))
}

/// Unused here; kept for callers that build an address from parts.
pub fn address(ip: Ipv4Addr, port: u16) -> SocketAddrV4 {
    SocketAddrV4::new(ip, port)
}

/// `text` as a JSON string literal (RFC 8259 section 7): quotes, backslash and control
/// characters escaped.
pub fn json_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// The engine op for one request of the listener (`WebScripts` action `webdriver` of the script
/// session: the Lean gate, then the protocol): `method`, `path` (the target as sent), `host`
/// (empty when the request had none), `origin` (only when the request had one), `peer`, and
/// `body` (the bytes as UTF-8; a body that is not UTF-8 gives `None`, and the caller answers 400
/// with no engine call).
pub fn engine_request(session: u64, request: &Request) -> Option<String> {
    let body = std::str::from_utf8(&request.body).ok()?;
    let mut out = format!(
        "{{\"op\":\"scriptSession\",\"action\":\"webdriver\",\"session\":{session},\"method\":{},\"path\":{},\"host\":{},\"peer\":{},\"body\":{}",
        json_string(&request.method),
        json_string(&request.target),
        json_string(request.host.as_deref().unwrap_or("")),
        json_string(&request.peer),
        json_string(body)
    );
    if let Some(origin) = &request.origin {
        out.push_str(",\"origin\":");
        out.push_str(&json_string(origin));
    }
    out.push('}');
    Some(out)
}

/// The engine op that starts the endpoint (`WebScripts` action `webdriverStart`): `address`,
/// `port`, `platform` "ios" and `dangerouslyEnable` true; with `client`, the network mode:
/// `dangerouslyEnableNetwork` true and `client` (the one peer address that the gate lets in).
/// The Lean gate decides: it refuses an address that is not loopback in the loopback mode, and
/// in the network mode an address or client that is not a private IPv4 address.
pub fn start_request(session: u64, address: &str, port: u16, client: Option<&str>) -> String {
    let mut out = format!(
        "{{\"op\":\"scriptSession\",\"action\":\"webdriverStart\",\"session\":{session},\"address\":{},\"port\":{port},\"platform\":\"ios\",\"dangerouslyEnable\":true",
        json_string(address)
    );
    if let Some(client) = client {
        out.push_str(",\"dangerouslyEnableNetwork\":true,\"client\":");
        out.push_str(&json_string(client));
    }
    out.push('}');
    out
}

/// The engine op that gives the endpoint's state (`WebScripts` action `webdriverCarry`), asked
/// of the engine session that a navigation replaces.
pub fn carry_request(session: u64) -> String {
    format!("{{\"op\":\"scriptSession\",\"action\":\"webdriverCarry\",\"session\":{session}}}")
}

/// The start op of the engine session that a navigation made (`start_request` with the same
/// address, port and client), with `carry` (the JSON text of the `carry` member that
/// `webdriverCarry` answered, unchanged) and `url` (the committed document). The Lean gate runs
/// the start checks again; `WebDriver.Carry.resume` keeps the secret, the lock count and the
/// WebDriver session (https://github.com/danbri/factoidal-core/issues/1473).
pub fn resume_request(session: u64, address: &str, port: u16, client: Option<&str>, carry: &str, url: &str) -> String {
    let mut out = start_request(session, address, port, client);
    out.pop();
    out.push_str(",\"carry\":");
    out.push_str(carry);
    out.push_str(",\"url\":");
    out.push_str(&json_string(url));
    out.push('}');
    out
}

/// The answer to a request whose body is not UTF-8 (no engine call).
pub fn not_utf8() -> Answer {
    Answer::json(400, "{\"value\":{\"error\":\"invalid argument\",\"message\":\"the body is not UTF-8\"}}")
}

/// The answer when the engine gave no usable reply (an error text, or no `status`).
pub fn engine_failed(message: &str) -> Answer {
    Answer::json(
        500,
        format!("{{\"value\":{{\"error\":\"unknown error\",\"message\":{}}}}}", json_string(message)),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::Shutdown;
    use std::time::Instant;

    fn quick() -> Limits {
        Limits {
            head_max: 16 * 1024,
            body_max: 1024 * 1024,
            io_timeout: Duration::from_millis(300),
            answer_timeout: Duration::from_millis(500),
        }
    }

    fn local(limits: Limits) -> Listener {
        start(SocketAddrV4::new(Ipv4Addr::LOCALHOST, 0), limits).expect("bind")
    }

    /// Sends `bytes`, closes the write side, and reads the whole answer.
    fn exchange(listener: &Listener, bytes: &[u8]) -> String {
        let mut stream = TcpStream::connect(listener.address()).unwrap();
        stream.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let _ = stream.write_all(bytes);
        let _ = stream.shutdown(Shutdown::Write);
        let mut out = Vec::new();
        let _ = stream.read_to_end(&mut out);
        String::from_utf8_lossy(&out).into_owned()
    }

    /// Answers every request with 200 and the request's fields as text, on a thread.
    fn echo(listener: Listener, count: usize) -> thread::JoinHandle<Vec<Request>> {
        thread::spawn(move || {
            let mut seen = Vec::new();
            while seen.len() < count {
                if let Some(p) = listener.next_timeout(Duration::from_secs(5)) {
                    seen.push(p.request.clone());
                    let body = format!("{} {}", p.request.method, p.request.target);
                    p.answer(Answer::json(200, body));
                } else {
                    break;
                }
            }
            seen
        })
    }

    #[test]
    fn refuses_unspecified() {
        assert!(matches!(start(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0), quick()), Err(StartError::Unspecified)));
    }

    #[test]
    fn one_request_round_trip_with_fields_and_peer() {
        let listener = local(quick());
        let address = listener.address();
        let worker = echo(listener, 1);
        let body = b"{\"capabilities\":{}}";
        let request = format!(
            "POST /secret/session HTTP/1.1\r\nHost: 192.168.1.20:4444\r\nOrigin: http://x\r\nContent-Length: {}\r\n\r\n",
            body.len()
        );
        let mut stream = TcpStream::connect(address).unwrap();
        stream.write_all(request.as_bytes()).unwrap();
        stream.write_all(body).unwrap();
        let mut out = String::new();
        stream.read_to_string(&mut out).unwrap();
        assert!(out.starts_with("HTTP/1.1 200 OK\r\n"), "{out}");
        assert!(out.contains("Connection: close\r\n"), "{out}");
        assert!(out.ends_with("POST /secret/session"), "{out}");
        let seen = worker.join().unwrap();
        assert_eq!(seen.len(), 1);
        assert_eq!(seen[0].host.as_deref(), Some("192.168.1.20:4444"));
        assert_eq!(seen[0].origin.as_deref(), Some("http://x"));
        assert_eq!(seen[0].peer, "127.0.0.1");
        assert_eq!(seen[0].body, body);
    }

    #[test]
    fn no_origin_is_none() {
        let listener = local(quick());
        let address = listener.address();
        let worker = echo(listener, 1);
        let mut stream = TcpStream::connect(address).unwrap();
        stream.write_all(b"GET /s/status HTTP/1.1\r\nHost: a\r\n\r\n").unwrap();
        let mut out = String::new();
        stream.read_to_string(&mut out).unwrap();
        let seen = worker.join().unwrap();
        assert_eq!(seen[0].origin, None);
        assert!(seen[0].body.is_empty());
    }

    fn refused(listener: &Listener, bytes: &[u8]) {
        let out = exchange(listener, bytes);
        assert!(out.starts_with("HTTP/1.1 400 "), "{out}");
        assert!(listener.next_timeout(Duration::from_millis(100)).is_none(), "the request reached the caller");
    }

    #[test]
    fn head_over_limit() {
        let listener = local(quick());
        let mut bytes = b"GET / HTTP/1.1\r\nX-Pad: ".to_vec();
        bytes.extend(std::iter::repeat_n(b'a', 17 * 1024));
        bytes.extend_from_slice(b"\r\n\r\n");
        refused(&listener, &bytes);
    }

    #[test]
    fn head_at_limit_passes() {
        let limits = quick();
        let listener = local(limits);
        let address = listener.address();
        let worker = echo(listener, 1);
        let start = b"GET / HTTP/1.1\r\nX-Pad: ";
        let pad = limits.head_max - start.len() - 4;
        let mut bytes = start.to_vec();
        bytes.extend(std::iter::repeat_n(b'a', pad));
        bytes.extend_from_slice(b"\r\n\r\n");
        assert_eq!(bytes.len(), limits.head_max);
        let mut stream = TcpStream::connect(address).unwrap();
        stream.write_all(&bytes).unwrap();
        let mut out = String::new();
        stream.read_to_string(&mut out).unwrap();
        assert!(out.starts_with("HTTP/1.1 200 "), "{}", &out[..out.len().min(80)]);
        assert_eq!(worker.join().unwrap().len(), 1);
    }

    #[test]
    fn body_over_limit() {
        let listener = local(quick());
        refused(&listener, b"POST / HTTP/1.1\r\nContent-Length: 1048577\r\n\r\n");
    }

    #[test]
    fn chunked_body() {
        let listener = local(quick());
        refused(&listener, b"POST / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n");
    }

    #[test]
    fn malformed_heads() {
        let listener = local(quick());
        refused(&listener, b"GARBAGE\r\n\r\n");
        refused(&listener, b"GET / HTTP/1.0\r\n\r\n");
        refused(&listener, b"GET  / HTTP/1.1\r\n\r\n");
        refused(&listener, b"GET / HTTP/1.1\r\nNo colon here\r\n\r\n");
        refused(&listener, b"GET / HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n");
        refused(&listener, b"POST / HTTP/1.1\r\nContent-Length: -1\r\n\r\n");
        refused(&listener, b"POST / HTTP/1.1\r\nContent-Length: 2\r\n\r\nabc");
        refused(&listener, b"GET / HTTP/1.1\r\n");
    }

    #[test]
    fn two_connections_at_once_are_served_one_after_the_other() {
        let listener = local(quick());
        let address = listener.address();
        let worker = echo(listener, 2);
        let a = thread::spawn(move || {
            let mut s = TcpStream::connect(address).unwrap();
            s.write_all(b"GET /a HTTP/1.1\r\nHost: h\r\n\r\n").unwrap();
            let mut out = String::new();
            s.read_to_string(&mut out).unwrap();
            out
        });
        let b = thread::spawn(move || {
            let mut s = TcpStream::connect(address).unwrap();
            s.write_all(b"GET /b HTTP/1.1\r\nHost: h\r\n\r\n").unwrap();
            let mut out = String::new();
            s.read_to_string(&mut out).unwrap();
            out
        });
        let (a, b) = (a.join().unwrap(), b.join().unwrap());
        assert!(a.ends_with("GET /a"), "{a}");
        assert!(b.ends_with("GET /b"), "{b}");
        assert_eq!(worker.join().unwrap().len(), 2);
    }

    #[test]
    fn slow_client_times_out_and_the_next_is_served() {
        let listener = local(quick());
        let address = listener.address();
        let begin = Instant::now();
        let mut slow = TcpStream::connect(address).unwrap();
        slow.write_all(b"GET / HTTP/1.1\r\nHo").unwrap();
        let mut out = String::new();
        slow.read_to_string(&mut out).unwrap();
        assert!(out.starts_with("HTTP/1.1 400 "), "{out}");
        assert!(begin.elapsed() >= Duration::from_millis(250));
        assert!(listener.next_timeout(Duration::from_millis(50)).is_none());
        let worker = echo(listener, 1);
        let mut next = TcpStream::connect(address).unwrap();
        next.write_all(b"GET /n HTTP/1.1\r\n\r\n").unwrap();
        let mut out = String::new();
        next.read_to_string(&mut out).unwrap();
        assert!(out.ends_with("GET /n"), "{out}");
        worker.join().unwrap();
    }

    #[test]
    fn no_answer_gives_503() {
        let listener = local(quick());
        let address = listener.address();
        let mut s = TcpStream::connect(address).unwrap();
        s.write_all(b"GET / HTTP/1.1\r\n\r\n").unwrap();
        let pending = listener.next_timeout(Duration::from_secs(2)).expect("request");
        let mut out = String::new();
        s.read_to_string(&mut out).unwrap();
        assert!(out.starts_with("HTTP/1.1 503 "), "{out}");
        assert!(!pending.answer(Answer::json(200, "late")));
    }

    #[test]
    fn stop_ends_the_thread() {
        let listener = local(quick());
        let address = listener.address();
        listener.stop();
        assert!(TcpStream::connect(address).is_err());
    }

    fn request(body: &[u8], origin: Option<&str>, host: Option<&str>) -> Request {
        Request {
            method: "POST".into(),
            target: "/abc/session".into(),
            host: host.map(str::to_string),
            origin: origin.map(str::to_string),
            peer: "192.168.1.20".into(),
            body: body.to_vec(),
        }
    }

    #[test]
    fn json_string_escapes() {
        assert_eq!(json_string("a\"b\\c\nd\u{1}é"), "\"a\\\"b\\\\c\\nd\\u0001é\"");
    }

    #[test]
    fn engine_request_fields() {
        let text = engine_request(7, &request(b"{\"x\":\"y\"}", None, Some("192.168.1.30:4444"))).unwrap();
        assert_eq!(
            text,
            "{\"op\":\"scriptSession\",\"action\":\"webdriver\",\"session\":7,\"method\":\"POST\",\"path\":\"/abc/session\",\"host\":\"192.168.1.30:4444\",\"peer\":\"192.168.1.20\",\"body\":\"{\\\"x\\\":\\\"y\\\"}\"}"
        );
    }

    #[test]
    fn engine_request_origin_only_when_sent_and_empty_host() {
        let text = engine_request(1, &request(b"", Some("http://evil.example"), None)).unwrap();
        assert!(text.contains("\"host\":\"\""), "{text}");
        assert!(text.ends_with(",\"origin\":\"http://evil.example\"}"), "{text}");
        assert!(!engine_request(1, &request(b"", None, None)).unwrap().contains("origin"));
    }

    #[test]
    fn start_request_modes() {
        assert_eq!(
            start_request(3, "127.0.0.1", 4444, None),
            "{\"op\":\"scriptSession\",\"action\":\"webdriverStart\",\"session\":3,\"address\":\"127.0.0.1\",\"port\":4444,\"platform\":\"ios\",\"dangerouslyEnable\":true}"
        );
        assert!(start_request(3, "192.168.1.30", 4444, Some("192.168.1.20"))
            .ends_with(",\"dangerouslyEnable\":true,\"dangerouslyEnableNetwork\":true,\"client\":\"192.168.1.20\"}"));
    }

    #[test]
    fn carry_and_resume_requests() {
        assert_eq!(carry_request(9), "{\"op\":\"scriptSession\",\"action\":\"webdriverCarry\",\"session\":9}");
        let text = resume_request(4, "192.168.1.30", 4444, Some("192.168.1.20"), "{\"secret\":\"s\"}", "https://a.example/\"x");
        assert!(text.starts_with("{\"op\":\"scriptSession\",\"action\":\"webdriverStart\",\"session\":4,"), "{text}");
        assert!(text.ends_with(",\"client\":\"192.168.1.20\",\"carry\":{\"secret\":\"s\"},\"url\":\"https://a.example/\\\"x\"}"), "{text}");
    }

    #[test]
    fn engine_request_refuses_a_body_that_is_not_utf8() {
        assert!(engine_request(1, &request(&[0xff, 0xfe], None, None)).is_none());
        assert_eq!(not_utf8().status, 400);
        assert_eq!(engine_failed("x\"y").body, b"{\"value\":{\"error\":\"unknown error\",\"message\":\"x\\\"y\"}}".to_vec());
    }
}
