//! Frame navigations that Lean gives a native session (`navigations:true`), loaded through
//! the desktop's HTTP transport from a local fixture server, with the real engine
//! (https://github.com/danbri/factoidal-core/issues/1537).
use crate::*;

use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::net::TcpListener;
use std::sync::mpsc;
use std::thread;

/// One request that the fixture server received.
struct Seen {
    method: String,
    path: String,
    content_type: String,
    body: Vec<u8>,
}

/// Serves `/frame.html` and echoes a POST to `/echo` (method, type and the raw body bytes)
/// as an HTML document in UTF-8.
fn serve(listener: TcpListener, seen: mpsc::Sender<Seen>) {
    for socket in listener.incoming() {
        let Ok(mut socket) = socket else { return };
        let _ = socket.set_read_timeout(Some(Duration::from_secs(5)));
        let mut reader = BufReader::new(socket.try_clone().expect("socket clone"));
        let mut line = String::new();
        if reader.read_line(&mut line).unwrap_or(0) == 0 {
            continue;
        }
        let mut parts = line.split_whitespace();
        let method = parts.next().unwrap_or_default().to_owned();
        let path = parts.next().unwrap_or_default().to_owned();
        let (mut length, mut content_type) = (0usize, String::new());
        loop {
            line.clear();
            if reader.read_line(&mut line).unwrap_or(0) == 0 || line == "\r\n" {
                break;
            }
            if let Some((name, value)) = line.split_once(':') {
                if name.eq_ignore_ascii_case("content-length") {
                    length = value.trim().parse().unwrap_or(0);
                } else if name.eq_ignore_ascii_case("content-type") {
                    content_type = value.trim().to_owned();
                }
            }
        }
        let mut body = vec![0; length];
        let _ = reader.read_exact(&mut body);
        let page: Vec<u8> = match path.as_str() {
            "/frame.html" => b"<p>FRAME-ONE</p>".to_vec(),
            "/echo" => [
                format!("<p>{method} {content_type} [").as_bytes(),
                &body,
                b"]</p>",
            ]
            .concat(),
            _ => b"missing".to_vec(),
        };
        let status = if page == b"missing" {
            "404 Not Found"
        } else {
            "200 OK"
        };
        let head = format!(
            "HTTP/1.1 {status}\r\nContent-Type: text/html; charset=utf-8\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
            page.len()
        );
        let _ = socket.write_all(head.as_bytes());
        let _ = socket.write_all(&page);
        let _ = seen.send(Seen {
            method,
            path,
            content_type,
            body,
        });
    }
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
fn script_and_form_frame_navigations_load_through_the_native_transport()
-> Result<(), Box<dyn Error>> {
    let listener = TcpListener::bind("127.0.0.1:0")?;
    let address = listener.local_addr()?;
    let (sent, seen) = mpsc::channel();
    thread::spawn(move || serve(listener, sent));
    network::FRAME_FIXTURE
        .set(socket_http1::SocketWorker::launch_fixture(address)?)
        .map_err(|_| "frame fixture already set")?;
    // A public address that Lean admits; the fixture worker connects every request to
    // the local server.
    let origin = format!("http://93.184.216.34:{}", address.port());
    // (a) a script sets the frame's src; (b) the frame's load submits a form POST into the
    // frame (target is its name), text/plain, with a non-ASCII value (c).
    let html = r#"<!doctype html><iframe id=f name=target></iframe>
<form id=form method=post action="/echo" target=target enctype="text/plain"><input name=a value="é"></form>
<script>
const f = document.getElementById('f');
let n = 0;
f.onload = () => {
  n++;
  console.log('frame ' + n + ' ' + f.contentDocument.body.textContent);
  if (n === 1) document.getElementById('form').submit();
};
f.src = '/frame.html';
</script>"#;
    let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
    let engine = Engine::open(Path::new(&library))?;
    let mut page = engine.session()?;
    let mut document = Document::remote_fixture(html.to_owned(), format!("{origin}/p.html"));
    let initial = start_document(&mut page, &mut document, 1, true, Viewport::unscaled(SIZE))?
        .ok_or("fixture is scripted")?;
    assert!(
        initial["navigations"].is_array(),
        "Lean gave no frame navigation: {initial}"
    );
    let mut logs: Vec<String> = Vec::new();
    let collect = |logs: &mut Vec<String>, turn: &Value| {
        logs.extend(
            turn["logs"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(Value::as_str)
                .map(str::to_owned),
        );
    };
    collect(&mut logs, &initial);
    let (waking, _) = page_scripting(Some(initial), &document.url, document.remote)?;
    let (session, mut wake) = waking.ok_or("page session retained")?;
    let deadline = Instant::now() + Duration::from_secs(20);
    while Instant::now() < deadline {
        if let Some(turn) = wake.advance(&mut page, &session, SIZE)? {
            collect(&mut logs, &turn);
            if logs.iter().any(|log| log.starts_with("frame 2")) {
                break;
            }
        } else {
            std::thread::sleep(Duration::from_millis(5));
        }
    }
    let frame_logs: Vec<&String> = logs
        .iter()
        .filter(|log| log.starts_with("frame "))
        .collect();
    // The HTML parser reads the body's CR LF as LF.
    assert_eq!(
        frame_logs,
        ["frame 1 FRAME-ONE", "frame 2 POST text/plain [a=é\n]"],
        "logs: {logs:?}"
    );
    let first = seen.recv_timeout(Duration::from_secs(1))?;
    assert_eq!(
        (first.method.as_str(), first.path.as_str()),
        ("GET", "/frame.html")
    );
    let post = seen.recv_timeout(Duration::from_secs(1))?;
    assert_eq!(
        (post.method.as_str(), post.path.as_str()),
        ("POST", "/echo")
    );
    assert_eq!(post.content_type, "text/plain");
    // C3 A9: the UTF-8 bytes of "é", sent as Lean encoded them
    assert_eq!(post.body, b"a=\xc3\xa9\r\n");
    Ok(())
}
