//! Native TLS transport over a socket opened to the endpoint approved by the engine.
//! Rustls and WebPKI are trusted for TLS and offline certificate verification.

use std::io::{self, Read, Write};
use std::net::TcpStream;
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

#[cfg(not(any(target_os = "ios", target_os = "android")))]
use rustls::RootCertStore;
use rustls::client::Resumption;
use rustls::pki_types::ServerName;
use rustls::{ClientConfig, ClientConnection, StreamOwned};

const HTTP_1_1: &[u8] = b"http/1.1";
const H2: &[u8] = b"h2";

/// The application protocols that a connection offers in TLS ALPN (RFC 7301). An exchange
/// that the engine can run with either codec offers HTTP/2 first; the streaming navigation
/// exchange, which has only the HTTP/1.1 codec, offers HTTP/1.1 only. The engine chooses the
/// codec from the agreed protocol (`web_http_codec`); this file only reports it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Offer {
    Http11,
    H2AndHttp11,
}

impl Offer {
    fn protocols(self) -> Vec<Vec<u8>> {
        match self {
            Offer::Http11 => vec![HTTP_1_1.to_vec()],
            Offer::H2AndHttp11 => vec![H2.to_vec(), HTTP_1_1.to_vec()],
        }
    }
}

fn client_config(offer: Offer) -> io::Result<Arc<ClientConfig>> {
    static HTTP11: OnceLock<Result<Arc<ClientConfig>, rustls::Error>> = OnceLock::new();
    static BOTH: OnceLock<Result<Arc<ClientConfig>, rustls::Error>> = OnceLock::new();
    let slot = match offer {
        Offer::Http11 => &HTTP11,
        Offer::H2AndHttp11 => &BOTH,
    };
    slot.get_or_init(|| {
        let provider = Arc::new(rustls::crypto::ring::default_provider());
        Ok(stream_config(trusted_config(provider)?, offer))
    })
    .clone()
    .map_err(io::Error::other)
}

/// Open TLS on a socket for the socket worker: the byte stream and the agreed ALPN protocol.
pub(crate) fn connect_stream(
    socket: TcpStream,
    server_name: &str,
    deadline: Instant,
    offer: Offer,
) -> io::Result<crate::socket_http1::Connected> {
    let stream = TlsStream::connect(socket, server_name, deadline, offer)?;
    let alpn = stream.alpn();
    Ok((Box::new(stream), alpn))
}

#[cfg(not(any(target_os = "ios", target_os = "android")))]
fn trusted_config(
    provider: Arc<rustls::crypto::CryptoProvider>,
) -> Result<ClientConfig, rustls::Error> {
    Ok(ClientConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()?
        .with_root_certificates(system_roots()?)
        .with_no_client_auth())
}

/// iOS and Android have no OpenSSL trust files for rustls-native-certs: the view host
/// (`tools/ios/view-host/src/tls_roots.rs`) chooses the platform verifier or the WebPKI roots
/// (owner, 2026-12-06, https://github.com/danbri/factoidal-core/issues/1473). The Android host
/// (https://github.com/danbri/factoidal-core/issues/1495) uses the same view host crate.
#[cfg(any(target_os = "ios", target_os = "android"))]
fn trusted_config(
    provider: Arc<rustls::crypto::CryptoProvider>,
) -> Result<ClientConfig, rustls::Error> {
    crate::tls_roots::client_config(provider)
}

#[cfg(not(any(target_os = "ios", target_os = "android")))]
fn system_roots() -> Result<RootCertStore, rustls::Error> {
    // rustls-native-certs would otherwise replace the operating system's trust store.
    for variable in ["SSL_CERT_FILE", "SSL_CERT_DIR"] {
        if std::env::var_os(variable).is_some() {
            return Err(rustls::Error::General(format!(
                "{variable} cannot override system TLS trust"
            )));
        }
    }
    let certificates = rustls_native_certs::load_native_certs();
    if !certificates.errors.is_empty() {
        return Err(rustls::Error::General(format!(
            "could not load system TLS trust roots: {:?}",
            certificates.errors
        )));
    }
    let mut roots = RootCertStore::empty();
    roots.add_parsable_certificates(certificates.certs);
    if roots.is_empty() {
        return Err(rustls::Error::General(
            "system TLS trust store is empty".to_owned(),
        ));
    }
    Ok(roots)
}

fn stream_config(mut config: ClientConfig, offer: Offer) -> Arc<ClientConfig> {
    config.alpn_protocols = offer.protocols();
    // Until the engine supplies a partition for resumption, keep sessions separate.
    config.resumption = Resumption::disabled();
    Arc::new(config)
}

/// An authenticated TLS byte stream for the engine's HTTP/1.1 and HTTP/2 clients.
pub(crate) struct TlsStream(StreamOwned<ClientConnection, DeadlineSocket>);

impl TlsStream {
    /// Authenticate the origin identity separately from the socket's pinned endpoint.
    /// The deadline covers the handshake and every subsequent byte operation.
    pub(crate) fn connect(
        socket: TcpStream,
        server_name: &str,
        deadline: Instant,
        offer: Offer,
    ) -> io::Result<Self> {
        Self::connect_with_config(socket, server_name, deadline, client_config(offer)?)
    }

    /// The protocol that ALPN agreed, if any.
    pub(crate) fn alpn(&self) -> Option<Vec<u8>> {
        self.0.conn.alpn_protocol().map(<[u8]>::to_vec)
    }

    fn connect_with_config(
        socket: TcpStream,
        server_name: &str,
        deadline: Instant,
        config: Arc<ClientConfig>,
    ) -> io::Result<Self> {
        let mut socket = DeadlineSocket { socket, deadline };
        socket.remaining()?;
        let identity = ServerName::try_from(server_name.to_owned())
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error))?;
        let mut connection =
            ClientConnection::new(config.clone(), identity).map_err(io::Error::other)?;
        connection.complete_io(&mut socket)?;
        socket.remaining()?;
        if connection.is_handshaking() {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "TLS handshake did not complete",
            ));
        }
        if let Some(protocol) = connection.alpn_protocol()
            && !config
                .alpn_protocols
                .iter()
                .any(|offered| offered == protocol)
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "TLS peer agreed a protocol that was not offered",
            ));
        }
        Ok(Self(StreamOwned::new(connection, socket)))
    }
}

impl Read for TlsStream {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        self.0.sock.remaining()?;
        self.0.read(bytes)
    }
}

impl Write for TlsStream {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0.sock.remaining()?;
        self.0.write(bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.0.sock.remaining()?;
        self.0.flush()
    }
}

struct DeadlineSocket {
    socket: TcpStream,
    deadline: Instant,
}

impl DeadlineSocket {
    fn remaining(&self) -> io::Result<Duration> {
        self.deadline
            .checked_duration_since(Instant::now())
            .filter(|duration| !duration.is_zero())
            .ok_or_else(|| io::Error::new(io::ErrorKind::TimedOut, "TLS stream deadline elapsed"))
    }

    fn timeout(error: io::Error) -> io::Error {
        // On Unix a timed-out blocking socket may report EAGAIN.
        if error.kind() == io::ErrorKind::WouldBlock {
            io::Error::new(io::ErrorKind::TimedOut, error)
        } else {
            error
        }
    }
}

impl Read for DeadlineSocket {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        self.socket.set_read_timeout(Some(self.remaining()?))?;
        self.socket.read(bytes).map_err(Self::timeout)
    }
}

impl Write for DeadlineSocket {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.socket.set_write_timeout(Some(self.remaining()?))?;
        self.socket.write(bytes).map_err(Self::timeout)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.remaining()?;
        self.socket.flush()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{BufRead, BufReader};
    use std::net::TcpListener;
    use std::path::Path;
    use std::sync::mpsc;
    use std::thread;

    use rustls::crypto::ring::cipher_suite::TLS13_AES_128_GCM_SHA256;
    use rustls::pki_types::{CertificateDer, PrivatePkcs8KeyDer};
    use rustls::{AlertDescription, CertificateError, ServerConfig, ServerConnection};
    use serde_json::json;

    use crate::socket_http1::{ByteStream, SocketWorker, complete_wire};

    const HOST: &str = "foafnaut.example";
    const TEST_TIMEOUT: Duration = Duration::from_secs(5);
    const PING: &[u8] = b"ping\x00\xff";
    const PONG: &[u8] = b"pong\xff\x00";

    fn aes_only_server(alpn: Vec<Vec<u8>>) -> (Arc<ServerConfig>, CertificateDer<'static>) {
        let certificate = rcgen::generate_simple_self_signed(vec![HOST.into()]).unwrap();
        let der = certificate.cert.der().clone();
        let key = PrivatePkcs8KeyDer::from(certificate.signing_key.serialize_der());
        let mut provider = rustls::crypto::ring::default_provider();
        provider.cipher_suites = vec![TLS13_AES_128_GCM_SHA256];
        let mut config = ServerConfig::builder_with_provider(Arc::new(provider))
            .with_protocol_versions(&[&rustls::version::TLS13])
            .unwrap()
            .with_no_client_auth()
            .with_single_cert(vec![der.clone()], key.into())
            .unwrap();
        config.alpn_protocols = alpn;
        (Arc::new(config), der)
    }

    fn start_peer(
        alpn: Vec<Vec<u8>>,
    ) -> (
        TcpStream,
        CertificateDer<'static>,
        thread::JoinHandle<io::Result<()>>,
    ) {
        let (config, der) = aes_only_server(alpn);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let socket = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let peer = thread::spawn(move || {
            let (socket, _) = listener.accept()?;
            socket.set_read_timeout(Some(TEST_TIMEOUT))?;
            socket.set_write_timeout(Some(TEST_TIMEOUT))?;
            let connection = ServerConnection::new(config).map_err(io::Error::other)?;
            let mut stream = StreamOwned::new(connection, socket);
            let mut incoming = [0; PING.len()];
            stream.read_exact(&mut incoming)?;
            assert_eq!(incoming, PING);
            stream.write_all(PONG)?;
            stream.flush()?;
            Ok(())
        });
        (socket, der, peer)
    }

    fn trust_fixture(der: CertificateDer<'static>) -> Arc<ClientConfig> {
        trust_fixture_offer(der, Offer::Http11)
    }

    fn trust_fixture_offer(der: CertificateDer<'static>, offer: Offer) -> Arc<ClientConfig> {
        let mut roots = RootCertStore::empty();
        roots.add(der).unwrap();
        stream_config(
            ClientConfig::builder()
                .with_root_certificates(roots)
                .with_no_client_auth(),
            offer,
        )
    }

    fn check_roundtrip(alpn: Vec<Vec<u8>>, agreed: Option<&[u8]>) {
        check_roundtrip_offer(alpn, Offer::Http11, agreed);
    }

    fn check_roundtrip_offer(alpn: Vec<Vec<u8>>, offer: Offer, agreed: Option<&[u8]>) {
        let (socket, der, peer) = start_peer(alpn);
        let mut tls = TlsStream::connect_with_config(
            socket,
            HOST,
            Instant::now() + TEST_TIMEOUT,
            trust_fixture_offer(der, offer),
        )
        .unwrap();
        assert_eq!(tls.0.conn.alpn_protocol(), agreed);
        assert_eq!(tls.alpn().as_deref(), agreed);
        assert_eq!(
            tls.0.conn.negotiated_cipher_suite(),
            Some(TLS13_AES_128_GCM_SHA256)
        );
        tls.write_all(PING).unwrap();
        tls.flush().unwrap();
        let mut reply = [0; PONG.len()];
        tls.read_exact(&mut reply).unwrap();
        assert_eq!(reply, PONG);
        peer.join().unwrap().unwrap();
    }

    #[test]
    fn carries_bytes_with_the_origin_name_and_http11_alpn() {
        check_roundtrip(vec![b"h2".to_vec(), HTTP_1_1.to_vec()], Some(HTTP_1_1));
    }

    #[test]
    fn supports_an_http11_server_without_alpn() {
        check_roundtrip(Vec::new(), None);
    }

    #[test]
    fn offers_http2_and_reports_the_agreed_protocol() {
        check_roundtrip_offer(
            vec![H2.to_vec(), HTTP_1_1.to_vec()],
            Offer::H2AndHttp11,
            Some(H2),
        );
        check_roundtrip_offer(vec![H2.to_vec()], Offer::H2AndHttp11, Some(H2));
        check_roundtrip_offer(vec![HTTP_1_1.to_vec()], Offer::H2AndHttp11, Some(HTTP_1_1));
        check_roundtrip_offer(Vec::new(), Offer::H2AndHttp11, None);
    }

    #[test]
    fn refuses_a_peer_that_only_offers_http2() {
        let (socket, der, peer) = start_peer(vec![b"h2".to_vec()]);
        let error = TlsStream::connect_with_config(
            socket,
            HOST,
            Instant::now() + TEST_TIMEOUT,
            trust_fixture(der),
        )
        .err()
        .expect("HTTP/2 was accepted");
        assert!(matches!(
            error
                .get_ref()
                .and_then(|cause| cause.downcast_ref::<rustls::Error>()),
            Some(rustls::Error::AlertReceived(
                AlertDescription::NoApplicationProtocol
            ))
        ));
        assert!(peer.join().unwrap().is_err());
    }

    #[test]
    fn refuses_the_wrong_origin_for_a_trusted_certificate() {
        let (socket, der, peer) = start_peer(vec![HTTP_1_1.to_vec()]);
        let error = TlsStream::connect_with_config(
            socket,
            "wrong.example",
            Instant::now() + TEST_TIMEOUT,
            trust_fixture(der),
        )
        .err()
        .expect("wrong name was accepted");
        assert!(matches!(
            error
                .get_ref()
                .and_then(|cause| cause.downcast_ref::<rustls::Error>()),
            Some(rustls::Error::InvalidCertificate(
                CertificateError::NotValidForName | CertificateError::NotValidForNameContext { .. }
            ))
        ));
        assert!(peer.join().unwrap().is_err());
    }

    // `system_roots` refuses SSL_CERT_FILE and SSL_CERT_DIR on purpose. The cloud container sets
    // SSL_CERT_FILE for its proxy, so there this test fails with "SSL_CERT_FILE cannot override
    // system TLS trust" (ErrorKind::Other) before any handshake (found 2026-12-08). Run it on a
    // machine with the system trust store and neither variable set, by name:
    // `cargo test tls::tests::system_trust -- --ignored`.
    #[test]
    #[ignore = "needs the system trust store, with SSL_CERT_FILE and SSL_CERT_DIR unset"]
    fn system_trust_refuses_an_unknown_issuer() {
        let (socket, _, peer) = start_peer(vec![HTTP_1_1.to_vec()]);
        let error = TlsStream::connect(socket, HOST, Instant::now() + TEST_TIMEOUT, Offer::Http11)
            .err()
            .expect("the ephemeral certificate was accepted by system trust");
        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
        assert!(matches!(
            error
                .get_ref()
                .and_then(|cause| cause.downcast_ref::<rustls::Error>()),
            Some(rustls::Error::InvalidCertificate(
                CertificateError::UnknownIssuer
            ))
        ));
        assert!(peer.join().unwrap().is_err());
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render with HTTP ABI"]
    fn packaged_engine_drives_https_and_returns_the_redirect()
    -> Result<(), Box<dyn std::error::Error>> {
        let (config, certificate) = aes_only_server(vec![HTTP_1_1.to_vec()]);
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let port = listener.local_addr()?.port();
        let worker = SocketWorker::launch({
            let trusted = trust_fixture(certificate);
            move |socket, name, deadline, _offer| {
                TlsStream::connect_with_config(socket, name, deadline, trusted.clone())
                    .map(|stream| (Box::new(stream) as Box<dyn ByteStream>, None))
            }
        })?;
        let path = std::env::var("FOAFNAUT_TEST_ENGINE")?;
        let engine = crate::engine::Engine::open(Path::new(&path))?;
        let session = engine.session()?;
        let binding = session.http1()?;
        let wire = json!({
            "id": 41, "address": "127.0.0.1", "port": port, "method": "GET",
            "url": format!("https://{HOST}:{port}/start"), "headers": []
        });
        for rejected in [
            json!({"tor": true}),
            json!({"address": ""}),
            json!({"port": 0}),
        ] {
            let mut rejected_wire = wire.clone();
            rejected_wire
                .as_object_mut()
                .unwrap()
                .extend(rejected.as_object().unwrap().clone());
            assert!(binding.start(&rejected_wire, 16).is_err());
        }
        let server = thread::spawn(move || -> io::Result<()> {
            let (socket, _) = listener.accept()?;
            socket.set_read_timeout(Some(TEST_TIMEOUT))?;
            socket.set_write_timeout(Some(TEST_TIMEOUT))?;
            let connection = ServerConnection::new(config).map_err(io::Error::other)?;
            let mut stream = StreamOwned::new(connection, socket);
            let mut reader = BufReader::new(&mut stream);
            let mut request = String::new();
            loop {
                let before = request.len();
                if reader.read_line(&mut request)? == 0 {
                    return Err(io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "request head was incomplete",
                    ));
                }
                if &request[before..] == "\r\n" {
                    break;
                }
            }
            assert!(request.starts_with("GET /start HTTP/1.1\r\n"));
            let request = request.to_ascii_lowercase();
            assert!(request.contains(&format!("\r\nhost: {HOST}:{port}\r\n")));
            assert!(!request.contains("\r\naccept:"));
            assert!(!request.contains("\r\naccept-encoding:"));
            assert_eq!(stream.conn.server_name(), Some(HOST));
            assert_eq!(
                stream.conn.negotiated_cipher_suite(),
                Some(TLS13_AES_128_GCM_SHA256)
            );
            stream.write_all(
                b"HTTP/1.1 302 Found\r\nLocation: /next\r\nContent-Length: 2\r\n\r\n\0\xff",
            )?;
            stream.flush()?;
            Ok(())
        });
        let (head, body) = pollster::block_on(complete_wire(
            &binding,
            &worker,
            &wire,
            16,
            Instant::now() + TEST_TIMEOUT,
            false,
        ))?;
        assert_eq!(head["id"], 41);
        assert_eq!(head["status"], 302);
        assert!(
            head["headers"]
                .as_array()
                .unwrap()
                .contains(&json!(["location", "/next"]))
        );
        assert_eq!(body, [0, 255]);
        server.join().unwrap()?;
        Ok(())
    }

    #[test]
    fn handshake_has_a_deadline() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let socket = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (hold, held) = mpsc::channel::<()>();
        let peer = thread::spawn(move || {
            let (_socket, _) = listener.accept().unwrap();
            let _ = held.recv_timeout(TEST_TIMEOUT);
        });
        let deadline = Instant::now() + Duration::from_millis(100);
        // A fixture trust anchor, not the system trust store: the test is about the deadline.
        // With `TlsStream::connect` it failed where SSL_CERT_FILE is set (the cloud container),
        // because `system_roots` refuses that variable before the handshake (2026-12-08).
        let (_, certificate) = aes_only_server(vec![HTTP_1_1.to_vec()]);
        let error = TlsStream::connect_with_config(socket, HOST, deadline, trust_fixture(certificate))
            .err()
            .expect("stalled handshake completed");
        assert_eq!(error.kind(), io::ErrorKind::TimedOut);
        drop(hold);
        peer.join().unwrap();
    }
}
