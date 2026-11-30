# Socket worker for Lean HTTP/1.1 exchanges

The engine session advances the HTTP exchange. The worker resolves
the name Lean supplies for DNS, or dials the numeric address and port
Lean approved. An HTTPS connector receives that connected socket, the
separate origin identity and the same absolute deadline. The worker
writes the engine's request bytes and reads within its requested limit
and the socket buffer size.
[Native host issue](https://github.com/danbri/factoidal-core/issues/1233)

The window can poll for a reply while it shows the current page. One
worker and one queue slot bound outstanding socket work. Dropping the
exchange shuts down an attached socket and discards queued byte
requests. An OS resolver already running may outlast the caller's
deadline. Its late answer is discarded. A queued, cancelled dial is
discarded before opening a socket. Clean EOF goes to the codec as EOF.
An I/O failure stays a transport error.

The loopback tests cover plain TCP, byte limits, independent TLS
identity and endpoint, transport errors, a cancelled read and a
cancelled queued dial. The HTTPS test connector observes the socket
and name and passes bytes through as a test. The packaged-engine
transcript needs the matching native engine with the HTTP ABI.
Browser timings are pending integration of this driver.
