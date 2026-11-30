//! The Rust host owns one continuation and answers its byte or drain effect.

use super::*;

const MAX_CHUNK: u32 = 64 * 1024;

#[derive(Clone, Copy)]
pub(crate) struct Http1Stream<'engine> {
    start: StartCall,
    step: ReceiveCall,
    free_exchange: FreeExchange,
    free_buffer: FreeBuffer,
    library: PhantomData<&'engine Library>,
}

pub(crate) enum Start<'engine> {
    Resolve(Resolve),
    Send {
        endpoint: Endpoint,
        request: Vec<u8>,
        next: Input<'engine>,
    },
}

pub(crate) enum Effect<'engine> {
    NeedBytes(Input<'engine>),
    Headers {
        response: Response,
        next: Drain<'engine>,
    },
    Body {
        bytes: Vec<u8>,
        next: Drain<'engine>,
    },
    Complete,
}

#[derive(Deserialize)]
#[serde(
    tag = "state",
    rename_all = "camelCase",
    rename_all_fields = "camelCase"
)]
enum StepMetadata {
    NeedBytes { id: u64, read_limit: u32 },
    Headers(Response),
    Body { id: u64 },
    Complete { id: u64 },
}

#[repr(u32)]
#[derive(Clone, Copy)]
enum Action {
    Receive = 0,
    Eof = 1,
    Drain = 2,
}

impl<'engine> Http1Stream<'engine> {
    pub(crate) fn load(library: &'engine Library) -> Result<Self> {
        // SAFETY: these additive native symbols use the signatures in web_http1.h.
        unsafe {
            Ok(Self {
                start: std::mem::transmute::<*mut c_void, StartCall>(
                    library.symbol(c"web_http1_stream_start")?.as_ptr(),
                ),
                step: std::mem::transmute::<*mut c_void, ReceiveCall>(
                    library.symbol(c"web_http1_stream_step")?.as_ptr(),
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
        let mut request = null_mut();
        let mut length = 0;
        // SAFETY: the input and output slots live throughout the call. All
        // returned allocations are wrapped before looking at reply metadata.
        let metadata = unsafe {
            (self.start)(
                wire.as_ptr(),
                body_limit,
                &mut handle,
                &mut request,
                &mut length,
            )
        };
        let metadata = Allocation::new(metadata.cast(), self.free_buffer);
        let request = Allocation::new(request, self.free_buffer);
        let handle = NonNull::new(handle).map(|pointer| StreamHandle {
            pointer,
            api: *self,
        });
        let request = request.bytes(length)?;
        match metadata.decode("web_http1_stream_start")? {
            StartMetadata::Resolve(resolve) => {
                if handle.is_some() || !request.is_empty() {
                    return Err("HTTP stream resolve returned exchange data".into());
                }
                Ok(Start::Resolve(resolve))
            }
            StartMetadata::Send(endpoint) => {
                let handle = handle.ok_or("HTTP stream send returned no handle")?;
                if request.is_empty() || endpoint.read_limit.get() > MAX_CHUNK {
                    return Err("invalid HTTP stream send reply".into());
                }
                let next = Input {
                    transfer: Transfer {
                        handle,
                        id: endpoint.id,
                        body_remaining: body_limit,
                        saw_head: false,
                        saw_eof: false,
                    },
                    read_limit: endpoint.read_limit.get(),
                };
                Ok(Start::Send {
                    endpoint,
                    request: request.to_vec(),
                    next,
                })
            }
        }
    }
}

struct StreamHandle<'engine> {
    pointer: NonNull<c_void>,
    api: Http1Stream<'engine>,
}

impl Drop for StreamHandle<'_> {
    fn drop(&mut self) {
        // SAFETY: this is the sole owner and the engine library remains live.
        unsafe { (self.api.free_exchange)(self.pointer.as_ptr()) };
    }
}

struct Transfer<'engine> {
    handle: StreamHandle<'engine>,
    id: u64,
    body_remaining: u32,
    saw_head: bool,
    saw_eof: bool,
}

pub(crate) struct Input<'engine> {
    transfer: Transfer<'engine>,
    read_limit: u32,
}

impl<'engine> Input<'engine> {
    pub(crate) fn read_limit(&self) -> u32 {
        self.read_limit
    }

    pub(crate) fn receive(self, bytes: &[u8]) -> Result<Effect<'engine>> {
        if bytes.len() > self.read_limit as usize {
            return Err("HTTP stream bytes exceed the engine's read limit".into());
        }
        self.transfer.step(Action::Receive, bytes)
    }

    pub(crate) fn eof(mut self) -> Result<Effect<'engine>> {
        self.transfer.saw_eof = true;
        self.transfer.step(Action::Eof, &[])
    }
}

pub(crate) struct Drain<'engine>(Transfer<'engine>);

impl<'engine> Drain<'engine> {
    pub(crate) fn resume(self) -> Result<Effect<'engine>> {
        self.0.step(Action::Drain, &[])
    }
}

impl<'engine> Transfer<'engine> {
    fn step(mut self, action: Action, bytes: &[u8]) -> Result<Effect<'engine>> {
        let mut body = null_mut();
        let mut length = 0;
        let api = self.handle.api;
        // SAFETY: the owning handle, byte slice and output slots stay live
        // throughout the call. The C ABI copies both inputs and outputs.
        let metadata = unsafe {
            (api.step)(
                self.handle.pointer.as_ptr(),
                bytes.as_ptr(),
                u32::try_from(bytes.len())?,
                action as u32,
                &mut body,
                &mut length,
            )
        };
        let metadata = Allocation::new(metadata.cast(), api.free_buffer);
        let body = Allocation::new(body, api.free_buffer);
        let payload = body.bytes(length)?;
        match metadata.decode("web_http1_stream_step")? {
            StepMetadata::NeedBytes { id, read_limit }
                if id == self.id
                    && !self.saw_eof
                    && payload.is_empty()
                    && read_limit <= MAX_CHUNK =>
            {
                Ok(Effect::NeedBytes(Input {
                    transfer: self,
                    read_limit,
                }))
            }
            StepMetadata::Headers(response)
                if response.id == self.id && !self.saw_head && payload.is_empty() =>
            {
                self.saw_head = true;
                Ok(Effect::Headers {
                    response,
                    next: Drain(self),
                })
            }
            StepMetadata::Body { id }
                if id == self.id
                    && self.saw_head
                    && (1..=MAX_CHUNK).contains(&length)
                    && length <= self.body_remaining =>
            {
                self.body_remaining -= length;
                Ok(Effect::Body {
                    bytes: payload.to_vec(),
                    next: Drain(self),
                })
            }
            StepMetadata::Complete { id }
                if id == self.id && self.saw_head && payload.is_empty() =>
            {
                Ok(Effect::Complete)
            }
            _ => Err("invalid HTTP streaming reply".into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::path::Path;

    #[test]
    #[ignore = "set FOAFNAUT_TEST_STREAM_ENGINE to the focused native streaming ABI library"]
    fn native_stream_effects_keep_headers_and_binary_body_separate() -> Result<()> {
        let file = std::env::var_os("FOAFNAUT_TEST_STREAM_ENGINE")
            .ok_or("missing streaming ABI library")?;
        let library = Library::open(Path::new(&file))?;
        let api = Http1Stream::load(&library)?;
        let resolve = json!({"id":17,"method":"GET","url":"https://fixture.example/file",
                            "resolve":true,"headers":[]});
        let Start::Resolve(dns) = api.start(&resolve, 4096)? else {
            return Err("expected a resolver effect".into());
        };
        assert_eq!(dns.host, "fixture.example");

        let wire = json!({"id":17,"method":"GET","url":"https://fixture.example/file",
                          "address":"93.184.216.34","port":443,"headers":[]});
        let begin = || -> Result<Input<'_>> {
            let Start::Send {
                endpoint,
                request,
                next,
            } = api.start(&wire, 4)?
            else {
                return Err("expected a request effect".into());
            };
            assert_eq!(endpoint.tls_name, "fixture.example");
            assert!(request.starts_with(b"GET /file HTTP/1.1\r\n"));
            assert_eq!(next.read_limit(), MAX_CHUNK);
            Ok(next)
        };
        let first =
            b"HTTP/1.0 200 OK\r\nContent-Disposition: attachment; filename=x.bin\r\n\r\n\0\xff";
        let Effect::Headers { response, next } = begin()?.receive(first)? else {
            return Err("headers were not produced before the body".into());
        };
        assert_eq!(response.status, 200);
        assert!(response.headers.contains(&(
            "content-disposition".into(),
            "attachment; filename=x.bin".into()
        )));
        let Effect::Body { bytes, next } = next.resume()? else {
            return Err("same-read body was not drained".into());
        };
        assert_eq!(bytes, [0, 255]);
        let Effect::NeedBytes(input) = next.resume()? else {
            return Err("close-delimited stream did not pause for input".into());
        };
        let Effect::Body { bytes, next } = input.receive(&[42, 0])? else {
            return Err("second read did not yield its body bytes".into());
        };
        assert_eq!(bytes, [42, 0]);
        let Effect::NeedBytes(input) = next.resume()? else {
            return Err("stream finished before EOF".into());
        };
        assert!(matches!(input.eof()?, Effect::Complete));

        // Abandoning a pending head frees the one continuation and has no body effect.
        let Effect::Headers { next, .. } = begin()?.receive(first)? else {
            return Err("missing cancellable head".into());
        };
        drop(next);
        let Effect::Headers { next, .. } =
            begin()?.receive(b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\n")?
        else {
            return Err("missing fixed-length head".into());
        };
        let Effect::NeedBytes(input) = next.resume()? else {
            return Err("missing fixed-length body input".into());
        };
        assert!(
            input
                .eof()
                .err()
                .is_some_and(|e| e.to_string().contains("truncated"))
        );
        Ok(())
    }
}
