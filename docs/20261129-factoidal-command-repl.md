# Factoidal command REPL, 29 November 2026

[Issue #1256](https://github.com/danbri/factoidal-core/issues/1256) adds a
read-only session to the executable shipped by `@factoidal/core`. Open an
RDF file with `.data`, select a persisted collection with `.store`, or choose
a SPARQL service with `.endpoint`. `.context` shows the current selection
and format. End a multiline SPARQL query with `.run`. `.format json` sends
structured results to standard output. Use `.help` for the full command list.

One-shot `query --data` and `query --endpoint` share the session's queries.
`shacl SHAPES --data RDF` and `shex SCHEMA --data RDF --focus TERM` share the
session's validation handlers. SHACL returns the engine's Turtle report and
a conformance flag. ShEx returns the engine's one-node verdict, with the
focus and optional shape term. The stable validation statuses are 0 for
conforms, 4 for does not conform, 1 for operational errors and 2 for CLI
usage errors. Each session exits with the status of its last operation.

The commands reuse Lean's Dataset and SPARQL APIs and the existing persisted
store query path. The terminal adapter has no history and writes prompts to
standard error. Remote SPARQL uses GET with an explicit results media type.
The endpoint context displays the origin. The terminal and HTTP adapter
behaviour was tested rather than proved. No Lean engine implementation changed.

## Verification

Used verified web artefacts from `build-92fc7ebec4e5-web`. The Node REPL,
SBM11 CLI and Dataset suites passed 23 tests, including three pre-existing
expected failures. All four REPL tests also passed under Deno. Packed `@factoidal/core` with `npm pack` and invoked the
installed executable with `npm exec --offline --package=<tarball> -- factoidal`.
The REPL and one-shot query returned byte-identical JSON. Endpoint checks used
a loopback SPARQL service. The new tests cover passing, non-conforming and
malformed SHACL and ShEx inputs in both modes.

## Ethereum

Read-only Ethereum remains open in this milestone. The existing capture
entry is `formal/lean4/evm-cleanroom/scripts/rpc/capture.mjs`. Its client
(`rpc-client.mjs` in the same directory) directly calls `node:http` and
`node:https` in `post`. These files are outside the npm package and do not
use the consolidated host transport. [Issue #1176](https://github.com/danbri/factoidal-core/issues/1176)
tracks moving the capture client to that transport. After this move, the
Ethereum CLI can share the read-only client and capture path for its pinned
block calls and distinguish RPC observations from local verification.
