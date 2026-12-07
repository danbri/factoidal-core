//! The native worker moves socket bytes. Lean runs the exchange on its
//! initialized session lane and supplies every socket effect.

use std::future::poll_fn;
use std::io::{self, Read, Write};
use std::net::{IpAddr, Shutdown, SocketAddr, TcpStream, ToSocketAddrs};
use std::sync::{Arc, Mutex, Weak, mpsc};
use std::task::Poll;
use std::thread;
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use crate::http1::stream;
use crate::http1::{Endpoint, Http1, Protocol, Receive, Resolve, Scheme, Start};
use crate::tls::Offer;

const MAX_RESOLVER_ADDRESSES: usize = 256;
const READ_CHUNK_BYTES: usize = 64 * 1024;

pub(crate) trait ByteStream: Read + Write {}
impl<T: Read + Write> ByteStream for T {}

/// An open byte stream and the protocol that TLS ALPN agreed on it (`None` on plain
/// TCP, or when the peer used no ALPN).
pub(crate) type Connected = (Box<dyn ByteStream>, Option<Vec<u8>>);

type TlsConnect = dyn Fn(TcpStream, &str, Instant, Offer) -> io::Result<Connected> + Send;
type Reply<T> = mpsc::SyncSender<io::Result<T>>;

pub(crate) struct SocketWorker {
    jobs: mpsc::SyncSender<Job>,
}

enum Job {
    Resolve {
        request: Resolve,
        deadline: Instant,
        lease: Weak<()>,
        reply: Reply<Vec<IpAddr>>,
    },
    Open(Open),
}

struct Open {
    endpoint: Endpoint,
    offer: Offer,
    request: Vec<u8>,
    deadline: Instant,
    cancel: Arc<Cancellation>,
    reads: mpsc::Receiver<ReadRequest>,
    reply: Reply<Option<Vec<u8>>>,
}

/// Octets to write (the engine's output, possibly empty), then one read.
struct ReadRequest {
    write: Vec<u8>,
    limit: usize,
    reply: Reply<Chunk>,
}

enum Chunk {
    Bytes(Vec<u8>),
    Eof,
}

struct Connection {
    reads: mpsc::SyncSender<ReadRequest>,
    deadline: Instant,
    background: bool,
    cancel: Arc<Cancellation>,
}

#[derive(Default)]
struct Cancellation {
    state: Mutex<SocketState>,
}

#[derive(Default)]
enum SocketState {
    #[default]
    Waiting,
    Open(TcpStream),
    Cancelled,
}

impl Cancellation {
    fn check(&self) -> io::Result<()> {
        let state = self
            .state
            .lock()
            .map_err(|_| io::Error::other("HTTP socket cancellation lock poisoned"))?;
        if matches!(*state, SocketState::Cancelled) {
            return Err(io::Error::new(
                io::ErrorKind::Interrupted,
                "HTTP socket cancelled",
            ));
        }
        Ok(())
    }

    fn attach(&self, socket: &TcpStream) -> io::Result<()> {
        let mut state = self
            .state
            .lock()
            .map_err(|_| io::Error::other("HTTP socket cancellation lock poisoned"))?;
        if matches!(*state, SocketState::Cancelled) {
            return Err(io::Error::new(
                io::ErrorKind::Interrupted,
                "HTTP socket cancelled",
            ));
        }
        *state = SocketState::Open(socket.try_clone()?);
        Ok(())
    }
}

impl Drop for Connection {
    fn drop(&mut self) {
        let mut state = self
            .cancel
            .state
            .lock()
            .unwrap_or_else(|error| error.into_inner());
        if let SocketState::Open(socket) = std::mem::replace(&mut *state, SocketState::Cancelled) {
            let _ = socket.shutdown(Shutdown::Both);
        }
    }
}

fn remaining(deadline: Instant) -> io::Result<Duration> {
    deadline
        .checked_duration_since(Instant::now())
        .filter(|duration| !duration.is_zero())
        .ok_or_else(|| io::Error::new(io::ErrorKind::TimedOut, "HTTP socket deadline elapsed"))
}

fn disconnected() -> io::Error {
    io::Error::new(io::ErrorKind::BrokenPipe, "HTTP socket worker disconnected")
}

fn queue<T>(channel: &mpsc::SyncSender<T>, value: T) -> io::Result<()> {
    channel.try_send(value).map_err(|error| match error {
        mpsc::TrySendError::Full(_) => {
            io::Error::new(io::ErrorKind::WouldBlock, "HTTP socket worker is busy")
        }
        mpsc::TrySendError::Disconnected(_) => disconnected(),
    })
}

async fn await_worker<T>(
    reply: mpsc::Receiver<io::Result<T>>,
    deadline: Instant,
    background: bool,
) -> io::Result<T> {
    if !background {
        return reply
            .recv_timeout(remaining(deadline)?)
            .map_err(|error| match error {
                mpsc::RecvTimeoutError::Timeout => {
                    io::Error::new(io::ErrorKind::TimedOut, "HTTP socket deadline elapsed")
                }
                mpsc::RecvTimeoutError::Disconnected => disconnected(),
            })?;
    }
    // The native UI polls its navigation future while displaying the old page.
    poll_fn(|_| {
        if let Err(error) = remaining(deadline) {
            return Poll::Ready(Err(error));
        }
        match reply.try_recv() {
            Ok(answer) => Poll::Ready(answer),
            Err(mpsc::TryRecvError::Disconnected) => Poll::Ready(Err(disconnected())),
            Err(mpsc::TryRecvError::Empty) => Poll::Pending,
        }
    })
    .await
}

impl SocketWorker {
    /// The TLS connector owns its stream and applies the same absolute deadline.
    /// It must return zero only on a clean close and propagate truncation as an I/O error.
    pub(crate) fn launch(
        tls: impl Fn(TcpStream, &str, Instant, Offer) -> io::Result<Connected> + Send + 'static,
    ) -> io::Result<Self> {
        Self::launch_with_connect(tls, TcpStream::connect_timeout)
    }

    #[cfg(test)]
    pub(crate) fn launch_fixture(address: SocketAddr) -> io::Result<Self> {
        Self::launch_with_connect(
            |_, _, _, _| Err(io::Error::other("the HTTP fixture received a TLS request")),
            move |_, timeout| TcpStream::connect_timeout(&address, timeout),
        )
    }

    fn launch_with_connect(
        tls: impl Fn(TcpStream, &str, Instant, Offer) -> io::Result<Connected> + Send + 'static,
        connect: impl Fn(&SocketAddr, Duration) -> io::Result<TcpStream> + Send + 'static,
    ) -> io::Result<Self> {
        // A blocking OS resolver can occupy the worker. One worker and one
        // queue slot bound the outstanding work even when a caller times out.
        let (jobs, receive) = mpsc::sync_channel(1);
        thread::Builder::new()
            .name("foafnaut-http1-socket".into())
            .spawn(move || {
                for job in receive {
                    match job {
                        Job::Resolve {
                            request,
                            deadline,
                            lease,
                            reply,
                        } => {
                            if let Some(_lease) = lease.upgrade() {
                                let answer = remaining(deadline).and_then(|_| resolve(request));
                                let _ = reply.send(answer);
                            }
                        }
                        Job::Open(open) => open.serve(&tls, &connect),
                    }
                }
            })?;
        Ok(Self { jobs })
    }

    async fn resolve(
        &self,
        request: Resolve,
        deadline: Instant,
        background: bool,
    ) -> io::Result<Vec<IpAddr>> {
        remaining(deadline)?;
        let active = Arc::new(());
        let (reply, answer) = mpsc::sync_channel(1);
        queue(
            &self.jobs,
            Job::Resolve {
                request,
                deadline,
                lease: Arc::downgrade(&active),
                reply,
            },
        )?;
        let result = await_worker(answer, deadline, background).await;
        drop(active);
        result
    }

    /// Open a connection and write `request` (if not empty). Gives the connection and the
    /// protocol that TLS ALPN agreed.
    async fn open(
        &self,
        endpoint: Endpoint,
        offer: Offer,
        request: Vec<u8>,
        deadline: Instant,
        background: bool,
    ) -> io::Result<(Connection, Option<Vec<u8>>)> {
        remaining(deadline)?;
        let cancel = Arc::new(Cancellation::default());
        let (reads, receiver) = mpsc::sync_channel(1);
        let (reply, answer) = mpsc::sync_channel(1);
        let connection = Connection {
            reads,
            deadline,
            background,
            cancel: cancel.clone(),
        };
        queue(
            &self.jobs,
            Job::Open(Open {
                endpoint,
                offer,
                request,
                deadline,
                cancel,
                reads: receiver,
                reply,
            }),
        )?;
        let alpn = await_worker(answer, deadline, background).await?;
        Ok((connection, alpn))
    }
}

fn resolve(request: Resolve) -> io::Result<Vec<IpAddr>> {
    let addresses: Vec<IpAddr> = (request.host.as_str(), request.port)
        .to_socket_addrs()?
        .take(MAX_RESOLVER_ADDRESSES + 1)
        .map(|address| address.ip())
        .collect();
    if addresses.len() > MAX_RESOLVER_ADDRESSES {
        return Err(io::Error::other("resolver returned too many addresses"));
    }
    Ok(addresses)
}

impl Open {
    fn connect(
        &self,
        tls: &TlsConnect,
        connect: &impl Fn(&SocketAddr, Duration) -> io::Result<TcpStream>,
    ) -> io::Result<Connected> {
        self.cancel.check()?;
        let address = SocketAddr::new(self.endpoint.address, self.endpoint.port);
        let socket = connect(&address, remaining(self.deadline)?)?;
        self.cancel.attach(&socket)?;
        match self.endpoint.scheme {
            Scheme::Http => Ok((
                Box::new(DeadlineSocket {
                    socket,
                    deadline: self.deadline,
                }),
                None,
            )),
            Scheme::Https => tls(socket, &self.endpoint.tls_name, self.deadline, self.offer),
        }
    }

    fn serve(
        self,
        tls: &TlsConnect,
        connect: &impl Fn(&SocketAddr, Duration) -> io::Result<TcpStream>,
    ) {
        let connection = self.connect(tls, connect).and_then(|(mut stream, alpn)| {
            if !self.request.is_empty() {
                stream.write_all(&self.request)?;
                stream.flush()?;
            }
            Ok((stream, alpn))
        });
        let mut stream = match connection {
            Ok((stream, alpn)) => {
                if self.reply.send(Ok(alpn)).is_err() {
                    return;
                }
                stream
            }
            Err(error) => {
                let _ = self.reply.send(Err(error));
                return;
            }
        };
        for read in self.reads {
            let answer = remaining(self.deadline).and_then(|_| {
                if !read.write.is_empty() {
                    stream.write_all(&read.write)?;
                    stream.flush()?;
                }
                read_chunk(&mut *stream, read.limit)
            });
            let finished = !matches!(&answer, Ok(Chunk::Bytes(_)));
            if read.reply.send(answer).is_err() || finished {
                break;
            }
        }
    }
}

impl Connection {
    async fn read(&mut self, limit: u32) -> io::Result<Chunk> {
        self.write_and_read(Vec::new(), limit).await
    }

    /// Write the engine's output octets, then read.
    async fn write_and_read(&mut self, write: Vec<u8>, limit: u32) -> io::Result<Chunk> {
        remaining(self.deadline)?;
        let limit = (limit as usize).min(READ_CHUNK_BYTES);
        let (reply, answer) = mpsc::sync_channel(1);
        queue(
            &self.reads,
            ReadRequest {
                write,
                limit,
                reply,
            },
        )?;
        await_worker(answer, self.deadline, self.background).await
    }
}

fn read_chunk(stream: &mut dyn ByteStream, limit: usize) -> io::Result<Chunk> {
    if limit == 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "empty HTTP socket read",
        ));
    }
    let mut bytes = vec![0; limit];
    let received = stream.read(&mut bytes)?;
    if received > bytes.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "provider exceeded the HTTP read buffer",
        ));
    }
    if received == 0 {
        return Ok(Chunk::Eof);
    }
    bytes.truncate(received);
    Ok(Chunk::Bytes(bytes))
}

struct DeadlineSocket {
    socket: TcpStream,
    deadline: Instant,
}

impl Read for DeadlineSocket {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        self.socket
            .set_read_timeout(Some(remaining(self.deadline)?))?;
        self.socket.read(bytes).map_err(socket_timeout)
    }
}

impl Write for DeadlineSocket {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.socket
            .set_write_timeout(Some(remaining(self.deadline)?))?;
        self.socket.write(bytes).map_err(socket_timeout)
    }

    fn flush(&mut self) -> io::Result<()> {
        remaining(self.deadline)?;
        self.socket.flush()
    }
}

fn socket_timeout(error: io::Error) -> io::Error {
    // A timed-out blocking Unix socket can report WouldBlock.
    if error.kind() == io::ErrorKind::WouldBlock {
        io::Error::new(io::ErrorKind::TimedOut, error)
    } else {
        error
    }
}

pub(crate) async fn complete_wire(
    binding: &Http1<'_>,
    worker: &SocketWorker,
    wire: &Value,
    body_limit: usize,
    deadline: Instant,
    background: bool,
) -> Result<(Value, Vec<u8>), Box<dyn std::error::Error>> {
    remaining(deadline)?;
    match binding.start(wire, body_limit)? {
        Start::Resolve(request) => {
            let id = request.id;
            let addresses = worker.resolve(request, deadline, background).await?;
            Ok((json!({"id":id,"addresses":addresses}), Vec::new()))
        }
        Start::Send {
            endpoint,
            request,
            exchange,
        } => {
            // The connection offers HTTP/2 and HTTP/1.1. The request octets wait until
            // the engine has chosen the codec from the protocol that TLS agreed.
            let (mut socket, alpn) = worker
                .open(
                    endpoint,
                    Offer::H2AndHttp11,
                    Vec::new(),
                    deadline,
                    background,
                )
                .await?;
            let (mut exchange, mut pending) = match binding.protocol(alpn.as_deref())? {
                Protocol::Http11 => (exchange, request),
                Protocol::H2 => {
                    drop(exchange);
                    binding.start_h2(wire, body_limit)?
                }
            };
            loop {
                let write = std::mem::take(&mut pending);
                let answer = match socket.write_and_read(write, exchange.read_limit()).await? {
                    Chunk::Bytes(bytes) => exchange.receive(&bytes, false)?,
                    Chunk::Eof => exchange.receive(&[], true)?,
                };
                match answer {
                    Receive::NeedBytes(next, output) => {
                        exchange = next;
                        pending = output;
                    }
                    Receive::Complete { response, body } => {
                        return Ok((
                            json!({
                                "id":response.id,
                                "status":response.status,
                                "statusText":response.status_text,
                                "headers":response.headers
                            }),
                            body,
                        ));
                    }
                }
            }
        }
    }
}

pub(crate) enum StreamStart<'engine> {
    Resolve(Value),
    Head {
        response: crate::http1::Response,
        body: StreamBody<'engine>,
    },
}

pub(crate) struct StreamBody<'engine> {
    socket: Connection,
    next: Option<stream::Drain<'engine>>,
}

async fn stream_read<'engine>(
    socket: &mut Connection,
    input: stream::Input<'engine>,
) -> Result<stream::Effect<'engine>, Box<dyn std::error::Error>> {
    // At zero capacity, one observed byte distinguishes EOF from excess input.
    match socket.read(input.read_limit().max(1)).await? {
        Chunk::Bytes(bytes) => input.receive(&bytes),
        Chunk::Eof => input.eof(),
    }
}

impl StreamBody<'_> {
    pub(crate) async fn chunk(&mut self) -> Result<Option<Vec<u8>>, Box<dyn std::error::Error>> {
        let Some(next) = self.next.take() else {
            return Ok(None);
        };
        let mut effect = next.resume()?;
        loop {
            match effect {
                stream::Effect::NeedBytes(input) => {
                    effect = stream_read(&mut self.socket, input).await?
                }
                stream::Effect::Body { bytes, next } => {
                    self.next = Some(next);
                    return Ok(Some(bytes));
                }
                stream::Effect::Complete => return Ok(None),
                stream::Effect::Headers { .. } => return Err("duplicate HTTP response head".into()),
            }
        }
    }
}

pub(crate) async fn begin_stream<'engine>(
    binding: &stream::Http1Stream<'engine>,
    worker: &SocketWorker,
    wire: &Value,
    body_limit: usize,
    deadline: Instant,
    background: bool,
) -> Result<StreamStart<'engine>, Box<dyn std::error::Error>> {
    remaining(deadline)?;
    match binding.start(wire, body_limit)? {
        stream::Start::Resolve(request) => {
            let id = request.id;
            let addresses = worker.resolve(request, deadline, background).await?;
            Ok(StreamStart::Resolve(json!({"id":id,"addresses":addresses})))
        }
        stream::Start::Send {
            endpoint,
            request,
            mut next,
        } => {
            // The streaming exchange has only the HTTP/1.1 codec: offer HTTP/1.1 only.
            let (mut socket, _) = worker
                .open(endpoint, Offer::Http11, request, deadline, background)
                .await?;
            loop {
                match stream_read(&mut socket, next).await? {
                    stream::Effect::NeedBytes(input) => next = input,
                    stream::Effect::Headers { response, next } => {
                        return Ok(StreamStart::Head {
                            response,
                            body: StreamBody {
                                socket,
                                next: Some(next),
                            },
                        });
                    }
                    _ => {
                        return Err(
                            "HTTP streaming transport did not return a response head".into()
                        );
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::future::Future;
    use std::io::{BufRead, BufReader};
    use std::net::TcpListener;
    use std::path::Path;
    use std::pin::pin;
    use std::task::{Context, Waker};

    const REQUEST: &[u8] = b"request\0\xff";
    const REPLY: &[u8] = b"reply\xff\0";
    const TIMEOUT: Duration = Duration::from_secs(5);

    fn raw_only(_: TcpStream, _: &str, _: Instant, _: Offer) -> io::Result<Connected> {
        Err(io::Error::other("unexpected TLS connection"))
    }

    fn endpoint(address: SocketAddr, https: bool) -> Endpoint {
        serde_json::from_value(json!({
            "id": 6,
            "address": address.ip(),
            "port": address.port(),
            "scheme": if https { "https" } else { "http" },
            "tlsName": "origin.example",
            "readLimit": 65536
        }))
        .unwrap()
    }

    fn fixture(
        reply: &'static [u8],
    ) -> io::Result<(SocketAddr, thread::JoinHandle<io::Result<()>>)> {
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let address = listener.local_addr()?;
        let server = thread::spawn(move || {
            let (mut socket, _) = listener.accept()?;
            socket.set_read_timeout(Some(TIMEOUT))?;
            socket.set_write_timeout(Some(TIMEOUT))?;
            let mut request = [0; REQUEST.len()];
            socket.read_exact(&mut request)?;
            assert_eq!(request, REQUEST);
            socket.write_all(reply)?;
            Ok(())
        });
        Ok((address, server))
    }

    fn pump<T>(future: impl Future<Output = T>) -> T {
        let mut future = pin!(future);
        let mut context = Context::from_waker(Waker::noop());
        let deadline = Instant::now() + TIMEOUT;
        loop {
            if let Poll::Ready(answer) = future.as_mut().poll(&mut context) {
                return answer;
            }
            assert!(Instant::now() < deadline);
            thread::yield_now();
        }
    }

    #[test]
    fn plain_socket_carries_bytes_and_reports_clean_eof() -> io::Result<()> {
        let (address, server) = fixture(REPLY)?;
        let worker = SocketWorker::launch(raw_only)?;
        let mut connection = pollster::block_on(worker.open(
            endpoint(address, false),
            Offer::Http11,
            REQUEST.to_vec(),
            Instant::now() + TIMEOUT,
            false,
        ))?
        .0;
        let mut bytes = Vec::new();
        while let Chunk::Bytes(part) = pollster::block_on(connection.read(1))? {
            assert_eq!(part.len(), 1);
            bytes.extend(part);
        }
        assert_eq!(bytes, REPLY);
        server.join().unwrap()?;
        Ok(())
    }

    #[test]
    fn tls_connector_gets_pinned_socket_and_separate_origin_name() -> io::Result<()> {
        let (address, server) = fixture(REPLY)?;
        let (observed, check) = mpsc::channel();
        let worker = SocketWorker::launch(move |socket, name, deadline, offer| {
            observed
                .send((socket.peer_addr()?, name.to_owned(), deadline))
                .unwrap();
            assert_eq!(offer, Offer::Http11);
            Ok((
                Box::new(DeadlineSocket { socket, deadline }) as Box<dyn ByteStream>,
                None,
            ))
        })?;
        let deadline = Instant::now() + TIMEOUT;
        let mut connection = pump(worker.open(
            endpoint(address, true),
            Offer::Http11,
            REQUEST.to_vec(),
            deadline,
            true,
        ))?
        .0;
        assert_eq!(
            check.try_recv().unwrap(),
            (address, "origin.example".into(), deadline)
        );
        let mut bytes = Vec::new();
        while let Chunk::Bytes(part) = pump(connection.read(u32::MAX))? {
            bytes.extend(part);
        }
        assert_eq!(bytes, REPLY);
        server.join().unwrap()?;
        Ok(())
    }

    #[test]
    fn engine_output_is_written_before_the_read() -> io::Result<()> {
        // The request goes with the first read (as for HTTP/2, after the codec choice).
        let (address, server) = fixture(REPLY)?;
        let worker = SocketWorker::launch(raw_only)?;
        let (mut connection, alpn) = pollster::block_on(worker.open(
            endpoint(address, false),
            Offer::H2AndHttp11,
            Vec::new(),
            Instant::now() + TIMEOUT,
            false,
        ))?;
        assert_eq!(alpn, None);
        let mut bytes = Vec::new();
        let mut write = REQUEST.to_vec();
        while let Chunk::Bytes(part) =
            pollster::block_on(connection.write_and_read(std::mem::take(&mut write), 64))?
        {
            bytes.extend(part);
        }
        assert_eq!(bytes, REPLY);
        server.join().unwrap()?;
        Ok(())
    }

    #[test]
    fn tls_truncation_is_a_transport_error() -> io::Result<()> {
        struct Truncated(DeadlineSocket);
        impl Read for Truncated {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "TLS close alert missing",
                ))
            }
        }
        impl Write for Truncated {
            fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                self.0.write(bytes)
            }
            fn flush(&mut self) -> io::Result<()> {
                self.0.flush()
            }
        }

        let (address, server) = fixture(&[])?;
        let worker = SocketWorker::launch(|socket, _, deadline, _| {
            Ok((
                Box::new(Truncated(DeadlineSocket { socket, deadline })) as Box<dyn ByteStream>,
                None,
            ))
        })?;
        let mut connection = pollster::block_on(worker.open(
            endpoint(address, true),
            Offer::Http11,
            REQUEST.to_vec(),
            Instant::now() + TIMEOUT,
            false,
        ))?
        .0;
        let error = pollster::block_on(connection.read(1))
            .err()
            .expect("truncation was accepted");
        assert_eq!(error.kind(), io::ErrorKind::UnexpectedEof);
        server.join().unwrap()?;
        Ok(())
    }

    #[test]
    fn dropping_background_driver_interrupts_pending_socket_read() -> io::Result<()> {
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let address = listener.local_addr()?;
        let server = thread::spawn(move || -> io::Result<()> {
            let (mut socket, _) = listener.accept()?;
            socket.set_read_timeout(Some(TIMEOUT))?;
            let mut request = [0; REQUEST.len()];
            socket.read_exact(&mut request)?;
            assert_eq!(request, REQUEST);
            assert_eq!(socket.read(&mut [0; 1])?, 0);
            Ok(())
        });
        let worker = SocketWorker::launch(raw_only)?;
        let mut connection = pump(worker.open(
            endpoint(address, false),
            Offer::Http11,
            REQUEST.to_vec(),
            Instant::now() + TIMEOUT,
            true,
        ))?
        .0;
        let mut read = Box::pin(connection.read(1));
        let mut context = Context::from_waker(Waker::noop());
        assert!(read.as_mut().poll(&mut context).is_pending());
        drop(read);
        drop(connection);
        server.join().unwrap()?;
        Ok(())
    }

    #[test]
    fn cancelled_queued_open_does_not_dial() -> io::Result<()> {
        let waiting = TcpListener::bind("127.0.0.1:0")?;
        waiting.set_nonblocking(true)?;
        let (address, server) = fixture(REPLY)?;
        let worker = SocketWorker::launch(raw_only)?;
        let deadline = Instant::now() + TIMEOUT;
        let connection = pump(worker.open(
            endpoint(address, false),
            Offer::Http11,
            REQUEST.to_vec(),
            deadline,
            true,
        ))?
        .0;
        server.join().unwrap()?;
        let mut open = Box::pin(worker.open(
            endpoint(waiting.local_addr()?, false),
            Offer::Http11,
            REQUEST.to_vec(),
            deadline,
            true,
        ));
        let mut context = Context::from_waker(Waker::noop());
        assert!(open.as_mut().poll(&mut context).is_pending());
        let blocked = pollster::block_on(worker.resolve(
            Resolve {
                id: 7,
                host: "127.0.0.1".into(),
                port: 80,
            },
            deadline,
            false,
        ));
        assert_eq!(blocked.unwrap_err().kind(), io::ErrorKind::WouldBlock);
        drop(open);
        drop(connection);

        // The resolver request confirms that the worker has finished the
        // cancelled job ahead of it in the same single-slot queue.
        loop {
            assert!(Instant::now() < deadline);
            let answer = worker.resolve(
                Resolve {
                    id: 7,
                    host: "127.0.0.1".into(),
                    port: 80,
                },
                deadline,
                false,
            );
            match pollster::block_on(answer) {
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => thread::yield_now(),
                other => {
                    assert_eq!(other?, ["127.0.0.1".parse::<IpAddr>().unwrap()]);
                    break;
                }
            }
        }
        let error = waiting.accept().expect_err("cancelled request connected");
        assert_eq!(error.kind(), io::ErrorKind::WouldBlock);
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render with HTTP ABI"]
    fn packaged_engine_drives_a_plain_socket() -> Result<(), Box<dyn std::error::Error>> {
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let port = listener.local_addr()?.port();
        let server = thread::spawn(move || -> io::Result<()> {
            let (mut socket, _) = listener.accept()?;
            socket.set_read_timeout(Some(TIMEOUT))?;
            socket.set_write_timeout(Some(TIMEOUT))?;
            let mut request = BufReader::new(&mut socket);
            let mut line = String::new();
            request.read_line(&mut line)?;
            assert_eq!(line, "GET /binary HTTP/1.1\r\n");
            while line != "\r\n" {
                line.clear();
                if request.read_line(&mut line)? == 0 {
                    return Err(io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "request head was incomplete",
                    ));
                }
            }
            socket.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n\0\xff")?;
            Ok(())
        });
        let path = std::env::var("FOAFNAUT_TEST_ENGINE")?;
        let engine = crate::engine::Engine::open(Path::new(&path))?;
        let session = engine.session()?;
        let binding = session.http1()?;
        let worker = SocketWorker::launch(raw_only)?;
        let wire = json!({
            "id": 1, "address": "127.0.0.1", "port": port, "method": "GET",
            "url": format!("http://fixture.example:{port}/binary"), "headers": []
        });
        let (head, body) = pump(complete_wire(
            &binding,
            &worker,
            &wire,
            2,
            Instant::now() + TIMEOUT,
            true,
        ))?;
        assert_eq!(head["status"], 200);
        assert_eq!(body, [0, 255]);
        server.join().unwrap()?;
        Ok(())
    }
}
