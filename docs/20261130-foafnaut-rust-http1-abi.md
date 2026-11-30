# Rust bindings for the Lean HTTP/1.1 exchange

The binding passes the engine's wire JSON to the native HTTP codec.
It turns the engine reply into typed Rust resolve, send, read or complete
data. The encoded request and response body are binary buffers. Ordered
headers include repeated field names. The engine determines all HTTP
framing and endpoint decisions.
[Native host issue](https://github.com/danbri/factoidal-core/issues/1233)

The binding and exchange borrow the engine library and stay on the
Lean-initialised session thread. Neither can move into the socket
worker. The worker can receive an endpoint and owned bytes. A receive
call transfers ownership of the exchange to its next read step. Any
completion, error or abandoned exchange drops the handle and calls the
matching native free operation. The same rule applies to returned
metadata and packet allocations.

Mock native calls check resolve, binary bytes, repeated fields, failed
decoding, read and body limits and early drops. The dynamic-library
test needs a matching packaged engine with the new exports. Browser
timings are pending integration with the socket worker.
