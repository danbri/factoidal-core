//! Rust owns the native HTTP exchange handle and copies the engine's effects.
//! The engine session lane calls the ABI. Socket workers receive ordinary Rust values
//! and bytes, never the ABI binding, handle or pointers. The borrowed library is not Send.

// An explicit path: the iOS host (`tools/ios/view-host`) includes this file with `#[path]`, and
// a nested module of a file loaded that way is found next to it, not in `http1/`.
#[path = "http1/stream.rs"]
pub(crate) mod stream;

use std::ffi::{CStr, CString, c_char, c_void};
use std::marker::PhantomData;
use std::net::IpAddr;
use std::num::NonZeroU32;
use std::ptr::{NonNull, null_mut};

use serde::{Deserialize, de::DeserializeOwned};
use serde_json::Value;

use crate::engine::Library;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type StartCall = unsafe extern "C" fn(
    *const c_char,
    u32,
    *mut *mut c_void,
    *mut *mut u8,
    *mut u32,
) -> *mut c_char;
type ReceiveCall =
    unsafe extern "C" fn(*mut c_void, *const u8, u32, u32, *mut *mut u8, *mut u32) -> *mut c_char;
type CodecCall = unsafe extern "C" fn(*const c_char) -> u32;
type FreeExchange = unsafe extern "C" fn(*mut c_void);
type FreeBuffer = unsafe extern "C" fn(*mut c_char);

#[derive(Clone, Copy)]
pub(crate) struct Http1<'engine> {
    start: StartCall,
    receive: ReceiveCall,
    start_h2: StartCall,
    receive_h2: ReceiveCall,
    codec: CodecCall,
    free_exchange: FreeExchange,
    free_buffer: FreeBuffer,
    library: PhantomData<&'engine Library>,
}

impl<'engine> Http1<'engine> {
    pub(crate) fn load(library: &'engine Library) -> Result<Self> {
        // SAFETY: the trusted engine library uses the signatures in web_render_shim.c.
        unsafe {
            Ok(Self {
                start: std::mem::transmute::<*mut c_void, StartCall>(
                    library.symbol(c"web_http1_start")?.as_ptr(),
                ),
                receive: std::mem::transmute::<*mut c_void, ReceiveCall>(
                    library.symbol(c"web_http1_receive")?.as_ptr(),
                ),
                start_h2: std::mem::transmute::<*mut c_void, StartCall>(
                    library.symbol(c"web_http2_start")?.as_ptr(),
                ),
                receive_h2: std::mem::transmute::<*mut c_void, ReceiveCall>(
                    library.symbol(c"web_http2_receive")?.as_ptr(),
                ),
                codec: std::mem::transmute::<*mut c_void, CodecCall>(
                    library.symbol(c"web_http_codec")?.as_ptr(),
                ),
                free_exchange: std::mem::transmute::<*mut c_void, FreeExchange>(
                    library.symbol(c"web_http1_free")?.as_ptr(),
                ),
                free_buffer: std::mem::transmute::<*mut c_void, FreeBuffer>(
                    library.symbol(c"web_render_free")?.as_ptr(),
                ),
                library: PhantomData,
            })
        }
    }

    pub(crate) fn start(&self, wire: &Value, body_limit: usize) -> Result<Start<'engine>> {
        let wire = CString::new(serde_json::to_vec(wire)?)?;
        let body_limit = u32::try_from(body_limit)?;
        let mut handle = null_mut();
        let mut packet = null_mut();
        let mut packet_len = 0;
        // SAFETY: the request and output slots are live for the call; the returned
        // allocations are all wrapped before decoding or returning an error.
        let metadata = unsafe {
            (self.start)(
                wire.as_ptr(),
                body_limit,
                &mut handle,
                &mut packet,
                &mut packet_len,
            )
        };
        let metadata = Allocation::new(metadata.cast(), self.free_buffer);
        let packet = Allocation::new(packet, self.free_buffer);
        let handle = NonNull::new(handle).map(|pointer| Handle {
            api: *self,
            pointer,
        });
        match metadata.decode("web_http1_start")? {
            StartMetadata::Resolve(resolve) => {
                if handle.is_some() || !packet.bytes(packet_len)?.is_empty() {
                    return Err("HTTP resolve returned exchange data".into());
                }
                Ok(Start::Resolve(resolve))
            }
            StartMetadata::Send(endpoint) => {
                let handle = handle.ok_or("HTTP send returned no exchange handle")?;
                let request = packet.bytes(packet_len)?;
                if request.is_empty() {
                    return Err("HTTP send returned no request bytes".into());
                }
                let exchange = Exchange {
                    handle,
                    id: endpoint.id,
                    read_limit: endpoint.read_limit,
                    body_limit,
                    receive: self.receive,
                    h2: false,
                };
                Ok(Start::Send {
                    endpoint,
                    request: request.to_vec(),
                    exchange,
                })
            }
        }
    }

    /// Lean's codec for a connection, from the ALPN protocol that TLS agreed (`None`:
    /// no ALPN or plain HTTP). The host passes the fact; the choice is Lean's.
    pub(crate) fn protocol(&self, alpn: Option<&[u8]>) -> Result<Protocol> {
        let text = CString::new(alpn.unwrap_or_default())
            .map_err(|_| "ALPN protocol contains a NUL octet")?;
        // SAFETY: the string is live for the call; the engine copies it.
        match unsafe { (self.codec)(text.as_ptr()) } {
            1 => Ok(Protocol::Http11),
            2 => Ok(Protocol::H2),
            _ => Err(format!(
                "the engine refuses the ALPN protocol {:?}",
                String::from_utf8_lossy(alpn.unwrap_or_default())
            )
            .into()),
        }
    }

    /// Start the HTTP/2 exchange of a wire on a connection where TLS agreed `h2`.
    /// Gives the exchange and the octets to write first.
    pub(crate) fn start_h2(
        &self,
        wire: &Value,
        body_limit: usize,
    ) -> Result<(Exchange<'engine>, Vec<u8>)> {
        let wire = CString::new(serde_json::to_vec(wire)?)?;
        let body_limit = u32::try_from(body_limit)?;
        let mut handle = null_mut();
        let mut packet = null_mut();
        let mut packet_len = 0;
        // SAFETY: as for `start`: live inputs and output slots; every output is wrapped.
        let metadata = unsafe {
            (self.start_h2)(
                wire.as_ptr(),
                body_limit,
                &mut handle,
                &mut packet,
                &mut packet_len,
            )
        };
        let metadata = Allocation::new(metadata.cast(), self.free_buffer);
        let packet = Allocation::new(packet, self.free_buffer);
        let handle = NonNull::new(handle).map(|pointer| Handle {
            api: *self,
            pointer,
        });
        let StartH2Metadata::Send { id, read_limit } = metadata.decode("web_http2_start")?;
        let handle = handle.ok_or("HTTP/2 send returned no exchange handle")?;
        let opening = packet.bytes(packet_len)?.to_vec();
        if opening.is_empty() {
            return Err("HTTP/2 send returned no octets".into());
        }
        let exchange = Exchange {
            handle,
            id,
            read_limit,
            body_limit,
            receive: self.receive_h2,
            h2: true,
        };
        Ok((exchange, opening))
    }
}

/// The codec that Lean chose for a connection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Protocol {
    Http11,
    H2,
}

#[derive(Deserialize)]
#[serde(
    tag = "state",
    rename_all = "camelCase",
    rename_all_fields = "camelCase"
)]
enum StartH2Metadata {
    Send { id: u64, read_limit: NonZeroU32 },
}

#[derive(Debug, Deserialize)]
pub(crate) struct Resolve {
    pub(crate) id: u64,
    pub(crate) host: String,
    pub(crate) port: u16,
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub(crate) enum Scheme {
    Http,
    Https,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Endpoint {
    pub(crate) id: u64,
    pub(crate) address: IpAddr,
    pub(crate) port: u16,
    pub(crate) scheme: Scheme,
    pub(crate) tls_name: String,
    read_limit: NonZeroU32,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Response {
    pub(crate) id: u64,
    pub(crate) status: u16,
    pub(crate) status_text: String,
    pub(crate) headers: Vec<(String, String)>,
}

#[derive(Deserialize)]
#[serde(tag = "state", rename_all = "camelCase")]
enum StartMetadata {
    Resolve(Resolve),
    Send(Endpoint),
}

#[derive(Deserialize)]
#[serde(
    tag = "state",
    rename_all = "camelCase",
    rename_all_fields = "camelCase"
)]
enum ReceiveMetadata {
    NeedBytes { id: u64, read_limit: NonZeroU32 },
    Complete(Response),
}

pub(crate) enum Start<'engine> {
    Resolve(Resolve),
    Send {
        endpoint: Endpoint,
        request: Vec<u8>,
        exchange: Exchange<'engine>,
    },
}

pub(crate) enum Receive<'engine> {
    /// More input is needed; the octets (HTTP/2 only) are written before the next read.
    NeedBytes(Exchange<'engine>, Vec<u8>),
    Complete {
        response: Response,
        body: Vec<u8>,
    },
}

struct Handle<'engine> {
    api: Http1<'engine>,
    pointer: NonNull<c_void>,
}

impl Drop for Handle<'_> {
    fn drop(&mut self) {
        // SAFETY: this is the sole owner, and the engine library remains loaded.
        unsafe { (self.api.free_exchange)(self.pointer.as_ptr()) };
    }
}

pub(crate) struct Exchange<'engine> {
    handle: Handle<'engine>,
    id: u64,
    read_limit: NonZeroU32,
    body_limit: u32,
    receive: ReceiveCall,
    h2: bool,
}

impl<'engine> Exchange<'engine> {
    pub(crate) fn read_limit(&self) -> u32 {
        self.read_limit.get()
    }

    /// Advance the exchange on its engine lane. Only a request for more bytes
    /// retains the handle. Every terminal result, error or dropped owner frees it.
    pub(crate) fn receive(mut self, bytes: &[u8], eof: bool) -> Result<Receive<'engine>> {
        let length = u32::try_from(bytes.len())?;
        if length > self.read_limit() {
            return Err("HTTP bytes exceed the engine's read limit".into());
        }
        let mut body = null_mut();
        let mut body_len = 0;
        let api = self.handle.api;
        let operation = if self.h2 {
            "web_http2_receive"
        } else {
            "web_http1_receive"
        };
        // SAFETY: the handle is exclusively owned and the input and output slots
        // remain live throughout the call. The C shim copies the input.
        let metadata = unsafe {
            (self.receive)(
                self.handle.pointer.as_ptr(),
                bytes.as_ptr(),
                length,
                u32::from(eof),
                &mut body,
                &mut body_len,
            )
        };
        let metadata = Allocation::new(metadata.cast(), api.free_buffer);
        let body = Allocation::new(body, api.free_buffer);
        match metadata.decode(operation)? {
            ReceiveMetadata::NeedBytes { id, read_limit } => {
                let output = body.bytes(body_len)?.to_vec();
                if id != self.id || eof || (!self.h2 && !output.is_empty()) {
                    return Err("invalid HTTP needBytes answer".into());
                }
                self.read_limit = read_limit;
                Ok(Receive::NeedBytes(self, output))
            }
            ReceiveMetadata::Complete(response) => {
                if response.id != self.id || body_len > self.body_limit {
                    return Err("invalid HTTP complete answer".into());
                }
                Ok(Receive::Complete {
                    response,
                    body: body.bytes(body_len)?.to_vec(),
                })
            }
        }
    }
}

struct Allocation {
    pointer: Option<NonNull<u8>>,
    free: FreeBuffer,
}

impl Allocation {
    fn new(pointer: *mut u8, free: FreeBuffer) -> Self {
        Self {
            pointer: NonNull::new(pointer),
            free,
        }
    }

    fn bytes(&self, length: u32) -> Result<&[u8]> {
        match (self.pointer, length) {
            (None, 0) => Ok(&[]),
            (Some(pointer), n) if n != 0 && isize::try_from(n).is_ok() => {
                // SAFETY: this owned C output is valid for its reported length
                // and the slice cannot outlive the owner.
                Ok(unsafe { std::slice::from_raw_parts(pointer.as_ptr(), n as usize) })
            }
            _ => Err("invalid HTTP binary buffer".into()),
        }
    }

    fn decode<T: DeserializeOwned>(&self, operation: &str) -> Result<T> {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Metadata<T> {
            Error { error: String },
            State(T),
        }

        let pointer = self
            .pointer
            .ok_or_else(|| format!("{operation} returned no metadata"))?;
        // SAFETY: the shim returns an owned, NUL-terminated JSON allocation.
        let bytes = unsafe { CStr::from_ptr(pointer.cast::<c_char>().as_ptr()) }.to_bytes();
        match serde_json::from_slice(bytes).map_err(|e| format!("{operation}: {e}"))? {
            Metadata::Error { error } => Err(format!("{operation}: {error}").into()),
            Metadata::State(state) => Ok(state),
        }
    }
}

impl Drop for Allocation {
    fn drop(&mut self) {
        if let Some(pointer) = self.pointer {
            // SAFETY: the C shim allocates metadata and binary packets with
            // the matching free function, and this wrapper is their sole owner.
            unsafe { (self.free)(pointer.cast::<c_char>().as_ptr()) };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;
    use std::path::Path;

    use serde_json::json;

    thread_local! {
        static LIVE: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    }

    fn update_live(buffer: bool, allocate: bool) {
        // get and set, not `LocalKey::update` (unstable `local_key_cell_update` on rustc 1.97).
        let (mut buffers, mut handles) = LIVE.get();
        let count = if buffer { &mut buffers } else { &mut handles };
        if allocate {
            *count += 1;
        } else {
            *count -= 1;
        }
        LIVE.set((buffers, handles));
    }

    fn allocate(bytes: &[u8]) -> *mut u8 {
        // SAFETY: malloc returns storage of the requested size, and the
        // fixture records its corresponding free.
        unsafe {
            let pointer = libc::malloc(bytes.len()).cast::<u8>();
            assert!(!pointer.is_null());
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), pointer, bytes.len());
            update_live(true, true);
            pointer
        }
    }

    fn metadata(message: &str) -> *mut c_char {
        let message = CString::new(message).unwrap();
        allocate(message.as_bytes_with_nul()).cast()
    }

    unsafe extern "C" fn free_buffer(pointer: *mut c_char) {
        // SAFETY: the fixture allocated the buffer with malloc.
        unsafe { libc::free(pointer.cast()) };
        update_live(true, false);
    }

    unsafe extern "C" fn free_handle(pointer: *mut c_void) {
        // SAFETY: the only owner frees the fixture's single boxed counter.
        drop(unsafe { Box::from_raw(pointer.cast::<u8>()) });
        update_live(false, false);
    }

    unsafe extern "C" fn start(
        wire: *const c_char,
        _: u32,
        handle: *mut *mut c_void,
        packet: *mut *mut u8,
        packet_len: *mut u32,
    ) -> *mut c_char {
        // SAFETY: the binding provides a live wire string and writable output slots.
        unsafe {
            let wire = CStr::from_ptr(wire).to_bytes();
            if wire == br#""resolve""# {
                return metadata(r#"{"state":"resolve","id":8,"host":"example.org","port":443}"#);
            }
            *handle = Box::into_raw(Box::new(0_u8)).cast();
            update_live(false, true);
            *packet = allocate(&[0, 255]);
            *packet_len = 2;
            if wire == br#""bad metadata""# {
                return metadata("{");
            }
            if wire == br#""error""# {
                return metadata(r#"{"error":"unsupported wire"}"#);
            }
            metadata(
                r#"{"state":"send","id":8,"address":"2001:db8::1","port":443,
                    "scheme":"https","tlsName":"example.org","readLimit":2}"#,
            )
        }
    }

    unsafe extern "C" fn receive(
        handle: *mut c_void,
        bytes: *const u8,
        len: u32,
        eof: u32,
        body: *mut *mut u8,
        body_len: *mut u32,
    ) -> *mut c_char {
        // SAFETY: the binding owns the fixture's counter and supplies the input
        // buffer and writable output slots for the duration of this call.
        unsafe {
            let step = &mut *handle.cast::<u8>();
            let input = std::slice::from_raw_parts(bytes, len as usize);
            if *step == 0 && input == [0, 255] && eof == 0 {
                *step += 1;
                return metadata(r#"{"state":"needBytes","id":8,"readLimit":1}"#);
            }
            *body = allocate(&[255, 0]);
            *body_len = 2;
            if *step == 1 && input == [1] && eof == 1 {
                return metadata(
                    r#"{"state":"complete","id":8,"status":200,"statusText":"OK",
                        "headers":[["x-field","first"],["x-field","second"]]}"#,
                );
            }
            metadata(r#"{"error":"unexpected input"}"#)
        }
    }

    unsafe extern "C" fn codec(alpn: *const c_char) -> u32 {
        // SAFETY: the binding passes a live NUL-terminated string.
        match unsafe { CStr::from_ptr(alpn) }.to_bytes() {
            b"" | b"http/1.1" => 1,
            b"h2" => 2,
            _ => 0,
        }
    }

    unsafe extern "C" fn start_h2(
        _: *const c_char,
        _: u32,
        handle: *mut *mut c_void,
        packet: *mut *mut u8,
        packet_len: *mut u32,
    ) -> *mut c_char {
        // SAFETY: the binding supplies writable output slots.
        unsafe {
            *handle = Box::into_raw(Box::new(0_u8)).cast();
            update_live(false, true);
            *packet = allocate(b"PRI");
            *packet_len = 3;
            metadata(r#"{"state":"send","id":8,"protocol":"h2","readLimit":2}"#)
        }
    }

    fn fixture() -> Http1<'static> {
        Http1 {
            start,
            receive,
            start_h2,
            receive_h2: receive,
            codec,
            free_exchange: free_handle,
            free_buffer,
            library: PhantomData,
        }
    }

    fn start_exchange(body_limit: usize) -> Exchange<'static> {
        let Start::Send {
            endpoint,
            request,
            exchange,
        } = fixture().start(&json!("send"), body_limit).unwrap()
        else {
            panic!("expected send");
        };
        assert_eq!(endpoint.id, 8);
        assert_eq!(endpoint.scheme, Scheme::Https);
        assert_eq!(endpoint.tls_name, "example.org");
        assert_eq!(endpoint.address.to_string(), "2001:db8::1");
        assert_eq!(endpoint.port, 443);
        assert_eq!(request, [0, 255]);
        assert_eq!(exchange.read_limit(), 2);
        assert_eq!(LIVE.get(), (0, 1));
        exchange
    }

    fn need_byte(exchange: Exchange<'static>) -> Exchange<'static> {
        let Receive::NeedBytes(exchange, output) = exchange.receive(&[0, 255], false).unwrap()
        else {
            panic!("expected needBytes");
        };
        assert_eq!(exchange.read_limit(), 1);
        assert!(output.is_empty());
        assert_eq!(LIVE.get(), (0, 1));
        exchange
    }

    #[test]
    fn lean_chooses_the_codec_from_the_alpn_fact() {
        let binding = fixture();
        assert_eq!(binding.protocol(None).unwrap(), Protocol::Http11);
        assert_eq!(
            binding.protocol(Some(b"http/1.1")).unwrap(),
            Protocol::Http11
        );
        assert_eq!(binding.protocol(Some(b"h2")).unwrap(), Protocol::H2);
        assert!(binding.protocol(Some(b"spdy/3")).is_err());
        assert!(binding.protocol(Some(b"h\0")).is_err());
    }

    #[test]
    fn starts_an_http2_exchange_with_its_opening_octets() {
        let (exchange, opening) = fixture().start_h2(&json!("send"), 16).unwrap();
        assert_eq!(opening, b"PRI");
        assert_eq!(exchange.read_limit(), 2);
        assert_eq!(LIVE.get(), (0, 1));
        drop(exchange);
        assert_eq!(LIVE.get(), (0, 0));
    }

    #[test]
    fn resolves_without_an_exchange() {
        let Start::Resolve(resolve) = fixture().start(&json!("resolve"), 16).unwrap() else {
            panic!("expected resolve");
        };
        assert_eq!(
            (resolve.id, resolve.host.as_str(), resolve.port),
            (8, "example.org", 443)
        );
        assert_eq!(LIVE.get(), (0, 0));
    }

    #[test]
    fn advances_with_binary_buffers_and_ordered_headers() {
        let exchange = need_byte(start_exchange(16));
        let Receive::Complete { response, body } = exchange.receive(&[1], true).unwrap() else {
            panic!("expected complete");
        };
        assert_eq!(
            (response.id, response.status, response.status_text.as_str()),
            (8, 200, "OK")
        );
        assert_eq!(
            response.headers,
            [
                ("x-field".into(), "first".into()),
                ("x-field".into(), "second".into())
            ]
        );
        assert_eq!(body, [255, 0]);
        assert_eq!(LIVE.get(), (0, 0));
    }

    #[test]
    fn frees_handle_and_packets_after_errors() {
        for malformed in ["bad metadata", "error"] {
            let error = fixture().start(&json!(malformed), 16).err().unwrap();
            assert!(error.to_string().contains("web_http1_start"));
            assert_eq!(LIVE.get(), (0, 0));
        }
        let error = start_exchange(16).receive(&[7], false).err().unwrap();
        assert_eq!(error.to_string(), "web_http1_receive: unexpected input");
        assert_eq!(LIVE.get(), (0, 0));
    }

    #[test]
    fn rejects_binary_bounds_and_frees_the_handle() {
        let exchange = need_byte(start_exchange(16));
        let error = exchange.receive(&[1, 2], false).err().unwrap();
        assert_eq!(
            error.to_string(),
            "HTTP bytes exceed the engine's read limit"
        );
        assert_eq!(LIVE.get(), (0, 0));

        let exchange = need_byte(start_exchange(1));
        let error = exchange.receive(&[1], true).err().unwrap();
        assert_eq!(error.to_string(), "invalid HTTP complete answer");
        assert_eq!(LIVE.get(), (0, 0));
    }

    #[test]
    fn frees_abandoned_exchange() {
        drop(start_exchange(16));
        assert_eq!(LIVE.get(), (0, 0));
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render with HTTP ABI"]
    fn packaged_engine_parses_a_binary_transcript() -> Result<()> {
        let path = std::env::var("FOAFNAUT_TEST_ENGINE")?;
        let engine = crate::engine::Engine::open(Path::new(&path))?;
        let session = engine.session()?;
        let binding = session.http1()?;
        let wire = json!({
            "id": 1, "address": "93.184.215.14", "port": 443, "method": "GET",
            "url": "https://example.org/", "headers": []
        });
        let Start::Send {
            endpoint,
            request,
            exchange,
        } = binding.start(&wire, 16)?
        else {
            return Err("expected a request from the packaged engine".into());
        };
        assert_eq!(endpoint.tls_name, "example.org");
        assert!(request.starts_with(b"GET / HTTP/1.1\r\n"));
        let bytes = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n\x00\xff";
        let Receive::Complete { response, body } = exchange.receive(bytes, false)? else {
            return Err("the packaged engine did not finish a complete response".into());
        };
        assert_eq!(response.status, 200);
        assert_eq!(body, [0, 255]);
        Ok(())
    }
}
