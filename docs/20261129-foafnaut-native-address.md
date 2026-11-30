# Native Foafnaut address entry and Back, 29 November 2026

Run the native binary with
`LIBWEB_RENDER --window LIBNATIVE_WINDOW --browser https://example.org/`.
Click the address or use Command-L on macOS or Control-L on Linux. Type an
address and press Return. Use the Back control or the platform Back shortcut
to return to the previous page. The existing `--url` content-only mode keeps
the HTTPS acceptance coordinates. The local-file, audio and click fixture
modes keep their existing presentation.

The packaged engine draws the address and navigation controls in the same
scene as the clipped page. It answers which control was pressed, how the
address edit changes, where an address goes, and how history moves. The
Rust host translates native keys and reads or writes the clipboard when the
engine asks. The host currently acts on network navigation routes. Search,
internal pages, tabs and the rest of the desktop interface are later work
under [the native desktop issue](https://github.com/danbri/factoidal-core/issues/1233).

A document fetched during a resize starts its script session at the current
viewport. The host uses the built-in engine's chrome height when sizing the
page view. In line with the existing Deno path, a link supplies its source page
as the network initiator. An address entered by the user or a history command
has an empty initiator. The engine remains responsible for referrer policy.

## Checks

Used the checksum-verified Apple Silicon desktop artefact from
[build 46314677457](https://github.com/danbri/factoidal-builds/actions/runs/46314677457).
Its engine is source commit `5364aadfd4ef`. On Apple Silicon a visible Cocoa
window received Command-L, typed text and Return, navigated from
`example.org` to `example.com`, then a click on the drawn Back control returned
it to `example.org`. Presentation was recorded for each destination. In that
single check, focused edits and page changes took 96–99 ms each to present.
This is a direct observation, not a sustained benchmark.

The Rust suite with the packaged engine passed three tests, including the
new composition, mouse focus, typed input and Back test. The host adapter
was tested. It changes no engine code or proofs, and reuses the existing
`WebShell.compose_page_clipped` and `WebShell.compose_links` results.

A paired 20-run headless comparison timed `--check-file click.html` from
process start through its render result on Apple Silicon, with the same
engine in both cases. The baseline was package host `9456a516a8bf`. It
differs from the branch base only in remote transfer handling, which the
local fixture bypasses. Times in milliseconds:

| Host | min | p50 | p95 | p99 | max |
| --- | ---: | ---: | ---: | ---: | ---: |
| Baseline | 136.80 | 137.60 | 141.95 | 198.83 | 198.83 |
| Address branch, no chrome | 135.32 | 136.40 | 141.57 | 183.91 | 183.91 |

Linux uses its existing SDL event and window handles. A Linux visible-input
run is still needed for this change.

## Finder startup

The native package's launcher opens an empty browser window when it receives
no arguments. Lean selects address focus for `about:blank`. Back can return
to the empty page without a network request. The packaged Mac executable
passed the no-argument launch, typed HTTPS navigation and clicked Back checks.
The initial frame took 4.4 ms inside the host. The fixture command still
opens the colour demo.
