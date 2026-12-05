# Binary layout sections for native browser frames

5 December 2026. Branch: `wip/bubblewrap-native-ui-reconciliation`.

The latest [optimised-host measurements](#optimised-rust-host-five-paired-runs-on-the-settings-engine)
and matching 85-case browser result follow the historical unoptimised results below.

The ordinary native browser now requests the binary layout transport already
used by the phone view. This removes the decimal boxes, glyph runs and links
from the JSON header of a plain browser frame, including frames with browser
chrome. Lean still builds the layout and chooses the render path. Rust reads
the packet envelope and GPU scene; the production browser does not rebuild
these layout arrays as JSON.

This extends the existing work in
[#1124](https://github.com/danbri/factoidal-core/issues/1124) and
[#1395](https://github.com/danbri/factoidal-core/issues/1395). The existing phone
measurements in
[the frame-path record](designissues/2026-12-03-bubblepopview-frame-path.md)
describe that earlier implementation. They are not measurements of this
browser change, and this record makes no browser frame-rate claim.

## Implementation boundary

[`WebDocument.answerWith`](../labs/demos/foafnaut/WebDocument.lean) previously
admitted plain layout sections only when the shell was absent. It now admits
them when the request explicitly sets `layoutSections:true` and the data form
is `.sections` or `.sectionsCpu`. Decimal and Base64 data forms retain their
existing layout JSON.

The desktop production
[`binary_frame_with_shell`](../labs/demos/foafnaut/native-desktop/src/main.rs)
sets this flag after preparing the ordinary browser request. The JSON
reference/diagnostic wrapper retains its arrays. Both production and tests use
[`Document::with_frame`](../labs/demos/foafnaut/native-desktop/src/document.rs),
which passes the same private resource preparation through the shared owned
session. It preserves styles, images, fonts, failed resources and document
syntax without duplicating their preparation in the test harness.

The existing compositor admission rule is unchanged. A native link frame still
forces the existing plain fallback where the compositor cannot provide that
contract. This change enables no additional compositor path and changes no
paint, shader, device-plan or hit-test policy.

## Packet and layout contract

The shared
[`frame_packet::decode_packet`](../labs/demos/foafnaut/native-core/src/frame_packet.rs)
reads the existing packet layout:

| Part | Encoding |
| --- | --- |
| Total packet byte length | One little-endian `u32` |
| Padded JSON byte length | One little-endian `u32` |
| Section count | One little-endian `u32` |
| Section lengths | One little-endian `u32` per section, excluding its padding |
| Header | JSON, padded by the producer to a four-byte boundary |
| Sections | The declared bytes of each section, followed by padding to a four-byte boundary |

The decoder checks the declared total, section-table bounds, JSON bounds, each
section and its padding bounds, and the final cursor before allocating the
borrowed section table. It accepts the actual section count; there is no
fixed-four-section assumption. Padding bounds are checked, not the values of
the padding bytes. The shared session's `with_frame` guard keeps the C answer
alive until its callback returns or unwinds. Section slices cannot outlive that
borrow.

[`WebRender.layoutSections`](../labs/demos/foafnaut/WebRender.lean) supplies two
additional sections. The header names them as
`"layout":{"section":N,"strings":N+1}` and sets
`webRender.layoutSections:true`. The existing profile, font-scope and optional
font-resource metadata remain in `webRender`; its `boxes`, `glyphRuns` and
`links` arrays are absent.

The numeric section consists of little-endian binary64 words. Its first four
words are the box, run, total glyph and link counts. The remaining records occur
in this order:

| Record | Words |
| --- | --- |
| Each box | `source, x, y, width, height` |
| Each run | `source, fontSize, fontStart, fontBytes, textStart, textBytes, glyphCount` |
| Each glyph, grouped in run order | `index, x, y, advance, clusterStart, clusterEnd` |
| Each link | `sourceNode, hrefStart, hrefBytes, x, y, width, height` |

The UTF-8 section concatenates each run's font name and text, followed by the
link targets. Starts and lengths are byte offsets, not character counts. For
counts `B`, `R`, `G` and `L`, the exact numeric word count is
`4 + 5*B + 7*R + 6*G + 7*L`. Natural numbers below `2^53` are represented
exactly by this existing encoder. The test reader restricts integer fields to
the exact safe-integer range through `2^53 - 1` and rejects non-finite values.

The packet names every section by index. In `.sectionsCpu`, the pixel section
follows the GPU data and tiles, and the two layout sections follow it. Consumers
must use the header's indices rather than infer them from the number of GPU
sections.

Production `decode_packet` validates the envelope. `scene_from_frame` checks
and materialises the named GPU data and tile sections, leaving the layout
contents unused. It does **not** validate the internal layout record structure.
The complete layout reader lives only in
[`frame_tests/layout.rs`](../labs/demos/foafnaut/native-desktop/src/frame_tests/layout.rs).
That reader checks the exact numeric size with checked arithmetic before
allocating records, the sum of per-run glyph counts, string bounds and strict
UTF-8, and the absence of unconsumed numeric words.

## Shell translation and cache boundaries

The section encoder receives the same page boxes and glyph runs as the old
plain JSON answer. Those arrays retain page coordinates; browser chrome glyphs
are not added to the page's run array. Only links receive the existing
`chrome height - shell scroll` translation through `plainLinkRegions`.

For a native link frame, the inline link array remains empty. The engine issues
the displayed-frame hit token separately from the translated link regions.
Comparing empty inline arrays therefore cannot establish native hit parity;
the differential also queries those tokens at visible link points.

Two caches have different keys and must remain distinct:

| Cache | Key and consequence |
| --- | --- |
| `layoutKept` | Its existing key is only `(layout serial, band top)`. It cannot identify chrome height or shell scroll. Shell-bearing plain frames bypass it, as do native-link frames, zero layout serials and frames with paint values. A shell-free, non-native plain frame retains the existing shared zero-band entry. |
| `plainKept` | `PlainKey` includes the shell, width, height, scroll content, native-link mode, layout-section mode and other rendering inputs. An identical complete plain answer can still be reused. A whole-answer hit does not construct layout sections again. |

The existing zero-band link operation, `moveLinks (· - Float.ofNat 0)`, remains
in the section path. This preserves the prior shell-free operation instead of
assuming a floating-point identity, including around signed zero.

## What the theorem establishes

`plainLayoutSections_compose` is a transport equality in
[`WebDocument.lean`](../labs/demos/foafnaut/WebDocument.lean). It states that
encoding the page boxes and glyph runs with `plainLinkRegions` produces the
same section pair as using the glyph runs and links from `WebShell.compose`.
Both sides retain the identical zero-band operation. Its proof term is `rfl`,
using the existing definitions, and the source includes `#print axioms` for the
build receipt.

This statement concerns the encoder's inputs and output bytes. It does not
prove the cache lookup, decimal JSON projection, Rust reader, session lifetime,
C ABI, generated native code, GPU execution or installed host behaviour. The
runtime differential covers those transport observations only to the extent
of its fixtures.

The focused overlay compilation checked `WebDocument` and printed the new
theorem's actual dependencies as `[propext, Classical.choice, Quot.sound]`.
That receipt names `WebDocument.lean` SHA-256
`0e37d88eeec5a0406d1b933af27c40772fc740342675ea4cc2a34ba2e40f9c99`.
It is a Lean module check, not a linked-engine result. The same overlay process
subsequently stopped at a separate CSS test fixture; that does not erase the
successful module/theorem check and is not reported as a full overlay pass.

## Differential contract

The engine tests use separate JSON and binary sessions in the same newly
built engine. Each receives identical documents, resources, fonts, viewports
and event sequences, while retaining its own native hit tokens and script
state. They compare every box, run, glyph and link in order before comparing
the remaining metadata.

IDs, counts, glyph indices, cluster bounds and all strings must match exactly.
GPU data words compare `f32::to_bits()` and tile words compare exactly, so the
scene comparison detects signed-zero changes as well as other bit changes.
The `float_roundtrip` JSON parser setting remains required; its earlier numeric
finding is recorded in [the frame-number receipt](20261205-native-frame-number-parity.md).

Layout geometry has a different existing wire contract: binary sections store
the original binary64 bits, while `boxesJSON`, `runJSON` and `Links.encode` call
Lean's `Float.toString`. A read-only disassembly of the installed Lean 4.33.1
Linux runtime traced `lean_float_to_string` to libc++ `std::to_string(double)`
and `snprintf` with `%f`. Under the ordinary nearest-even floating-point
environment this produces six fractional decimal digits. The comparator
therefore computes `format!("{binary:.6}").parse::<f64>()` and requires those
bits to equal the parsed JSON value. It adds no epsilon or ULP budget. This is
a toolchain-specific projection boundary and must be rechecked if that runtime
formatter changes. Pure tests cover exact half-micro ties, negative values,
signed zero and a changed next decimal.

Only after these comparisons does the harness remove the checked layout
arrays/section markers and GPU-storage fields to compare the remaining
metadata. It independently requires the binary header to omit all three
arrays, preventing an accidental decimal fallback from passing as the new
path.

The prepared engine coverage is:

| Check | Purpose |
| --- | --- |
| Existing 42 browser-frame comparisons | HTML, forms and mixed HTML/SVG at 1x and 2x; first/repeated paint, wheel, Find, selection, splash and resize, now including every layout record |
| Production binary wrapper | Calls `binary_frame_with_shell` itself and requires binary layout markers and absent JSON arrays |
| Cache, shell and link-mode transitions | Primes the layer cache at zero and nonzero bands; alternates shell/plain, shell-free, scroll, chrome-only changes, repeated frames and native/inline links at two scales |
| Fractional UTF-8 fixture | Several glyph runs, fractional boxes, non-ASCII text/targets and positive native-link hits |
| Existing 195 animation-frame comparisons | Separate JSON and binary script sessions for transform, opacity and width animation, retaining the displayed-sample hit checks |
| CPU-pixel packet | A small frame verifies pixel length, layout-section placement and full scene/layout/metadata parity |

## Signed-zero finding and local scene-writer repair

The first exact-source engine for this change was built from commit
`7291cd24b970f022dec3e950b5b8239c19a40079`. Its library SHA-256 was
`b1ef2966098a40211861c2de9790f3f724338c81c1500dfb6af57c661adf8e14`.
The integrated ignored browser suite passed 72 of 75 checks. Two failures
were in the ordinary frame and cache-transition differentials after scrolling:
GPU word 30 was negative zero (`0x80000000`) in binary and positive zero
(`0x00000000`) after JSON decoding. A separate CSS fixture accounted for the
third failure. The animation, CPU-section and production-wrapper checks
already passed on that engine. These observations are retained as a failing
candidate receipt, not a completed differential gate.

The scene-local decimal writer in
[`SVG.lean`](../labs/demos/foafnaut/SVG.lean) used an integer shortcut:
`Float.ofInt integer == x`. Floating-point equality accepts negative zero
as integer zero, so the writer emitted `"0"`. The binary writer preserves
`value.toFloat32.toBits`. The repair tests the binary64 negative-zero bit
pattern and emits `"-0.0"`; every other value delegates to the unchanged
`Rendering.FloatFormat.format`. The existing exact GPU comparator remains
unchanged. No equivalence between positive and negative zero in shader
execution is assumed.

The local cached list writer retains one pass, the existing bit-keyed cache
and its `Valid` invariant. Negative zero emits its literal without changing
that cache. The source states and proves the negative-zero spelling, exact
agreement with the old formatter for all other bit patterns, and equality
between the cached writer and its reference list mapping. These properties
concern decimal output and cache transport. They do not prove the JSON
parser, compiled native code, GPU execution or installed pixel output.
The shared CSS formatter, layout geometry projection and binary scene writer
are unchanged. Inspector transform and clip numbers supplied by the same
local SVG formatter also receive the corrected negative-zero spelling.

Focused compilation checked the full SVG module and three new guards at
source SHA-256
`8deba2a875deacf35ecb2182cfbaff8cabb46ae1403db65de5de99a06c632545`.
The three new axiom reports contained only
`[propext, Classical.choice, Quot.sound]`. That run took 22.98 seconds with
1,181,740 KiB peak child RSS; the 7,216 protected production build artifacts
were unchanged. The shared-core midpoint regression now also checks parsed
`-0.0`/`0` and their binary32 words exactly, and passed with all 29 core tests,
formatting and all-target Clippy. The subsequently linked exact-source engine
and repaired layout comparisons passed, as recorded below.

## Evidence as of 5 December 2026

| Gate | Result |
| --- | --- |
| Integrated desktop formatting and all-target Clippy with warnings denied | Passed |
| Integrated ordinary desktop tests | 48 passed, 0 failed, 78 ignored; the ignored count includes the engine and measurement checks plus the other integrated browser work |
| Three new pure layout-reader/comparator tests | Passed within that ordinary suite |
| Shared core formatting, all-target Clippy and ordinary tests | Passed; 29 tests |
| Shared core Android `aarch64-linux-android` compiler check | Passed; this is not an Android application/device run |
| New Lean transport theorem and actual axiom output | Focused `WebDocument` compilation passed; `[propext, Classical.choice, Quot.sound]` |
| First exact-source layout engine | Built and checked at `7291cd24`; integrated browser suite 72/75, with the two signed-zero failures detailed above |
| Scene-local signed-zero properties and literal transport regression | Focused SVG compile/guards/axiom checks and all 29 shared-core tests passed |
| Repaired exact-source engine and all five frame/layout integration checks | Passed at `7e68e95d`, with the exact bit comparator retained; all layout records and cache/link transitions checked |
| Isolated transport measurement | Five invocations passed; 180 observations, 15 per phase and layout mode; results below |
| Installed iPhone, iPad and macOS browser frame-rate/interaction acceptance | Not measured by this change |

The repaired engine was built from exact commit
`7e68e95d007e2657ca1a0a3064f66d52a03eb80b`; its library SHA-256 is
`74d6deaa0b1004c0ad3f22e12b6cbf6e995eb677e6c6206588975170d4d111f1`.
The complete native build, 35 runtime guards, 18 lab test files and native
engine gates passed. The applicable ignored desktop suite then passed 75 of
77 checks, including all five frame/layout integration checks in the table
above. Both failures stopped at the new standalone-SVG diagnostic assertion:
an omitted `diagnostics` member was incorrectly required to be an empty array.
The first targeted rerun then exposed a second test assumption: page-relative
box metadata was incorrectly expected to include browser chrome. After those
test-only contract corrections, both selected-local and URL-loaded SVG checks passed
against the same engine, retaining the separate on-screen source-rectangle
hit assertion. These are a 75/77 full-suite receipt plus a 2/2 targeted receipt,
not a claim that a second complete suite was run.

The ordinary suite compiles the ignored harness but does not execute its engine
calls. The repaired-engine checks above executed them. The separate CSS
startup-cost measurement is recorded independently and is not included in the
layout transport numbers below.

## Transport measurement

The ignored
[`measure_binary_browser_layout_transport`](../labs/demos/foafnaut/native-desktop/src/frame_tests/measure.rs)
uses the existing long-text phone fixture, three fresh-session trials, and
binary calls with `layoutSections:false` and `true`. Mode order alternates
between trials. Each trial measures initial, repeated, chrome-only,
repeated-chrome, new-width layout and repeated-new-layout requests.

Each row reports the validated packet's padded JSON bytes, total section bytes,
packet bytes, section count, GPU word counts, call time, normal production
decode time and engine `frameWork` counters. Call time includes document
preparation and FFI marshalling; font installation and browser request
construction precede it. Decode time includes envelope/JSON parsing and normal
GPU scene materialisation, with no test-only layout decoding.

Assertions concern shape, header reduction, equal GPU word counts and
whole-answer reuse on repeated requests. There are no timing thresholds.

### Exact measured source and environment

Five isolated invocations ran against the `7e68e95d` engine and host commit
above. Every invocation began with a clean working tree, exited successfully,
and verified that all captured Rust source hashes stayed unchanged. Each
invocation used three fresh-session trials per mode, for **180 total rows and
15 observations per phase/mode cell**. The fixture is the existing
[`long-text.html`](../tools/ios/fixtures/long-text.html), 91,520 bytes, SHA-256
`e995152785f48d34d7a3c8e145097ab3871bde34042af5cd2caaf0dceb0af812`.
The first four phases use an 800 × 600 viewport; the final two use 640 × 600.
The chrome-only change sets the existing shell `loading` field to `true`.

The host was a Linux x86-64 container, kernel 6.18.64 with glibc 2.41, reporting
nine logical/affinity CPUs. One-minute load averages before the five invocations
were 0.021, 0.175, 0.439, 0.526 and 0.599; the last post-run value was 0.661.
No other project build or engine workload ran concurrently. CPU quota,
power and thermal state were not exposed by the recorded host probe.
Cargo explicitly reported the **unoptimized test profile**, with Rust debug
information disabled. These are host transport measurements, not release-host,
GPU, browser presentation or device measurements.

`callMs` ends when the borrowed packet callback begins. It includes the
Document's request preparation, JSON request serialization, FFI render call
and answer handoff, but excludes font installation, browser request
construction and the subsequent decoding. `decodeMs` ends after the ordinary
packet-envelope/JSON parser and GPU scene materializer complete. It does not
decode the binary layout records for comparison, draw a frame, load a URL,
present a window or wait for a display. The combined path still performs
other unmeasured work, so these values must not be converted into a browser
frame-rate estimate.

### Packet bytes and cache observations

All 15 observations at each endpoint had exactly the byte counts below.
The two repeated endpoints have the same bytes as their preceding initial,
chrome-only or new-layout request. Section bytes exclude per-section padding;
packet bytes include the length table and padding.

| Endpoint | Layout mode | Padded JSON bytes | Section bytes | Complete packet bytes | Sections |
| --- | --- | ---: | ---: | ---: | ---: |
| initial | JSON arrays | 6,147,376 | 1,609,540 | 7,756,936 | 2 |
| initial | Sections | 21,960 | 7,537,457 | 7,559,448 | 4 |
| chrome-only | JSON arrays | 6,147,376 | 1,611,472 | 7,758,868 | 2 |
| chrome-only | Sections | 21,960 | 7,539,389 | 7,561,380 | 4 |
| new-layout | JSON arrays | 6,138,444 | 1,411,528 | 7,549,992 | 2 |
| new-layout | Sections | 21,960 | 7,329,565 | 7,351,556 | 4 |

At the initial endpoint, moving layout records out of JSON reduces the header
by **99.64%** and the complete packet by **2.55%**. Most bytes move into
binary sections; the much larger decode reduction below comes from avoiding
construction of the decimal layout arrays in the normal browser decoder.
It does not imply a comparable reduction in all transmitted or stored bytes.

Every trial and mode reported the same cache-work result for each phase:
initial and new-width requests performed one layout; chrome-only performed
no layout and kept the existing page layout; all three repeated requests
reported `framesKept:1`, `layouts:0` and `kept:1`. Both modes produced identical
GPU word counts: 310,876 scene / 91,509 tile words initially, 311,344 / 91,524
with loading chrome, and 273,796 / 79,086 at the new width. These observations
confirm that the section opt-in retained the exercised whole-answer cache
hits. They do not establish cache behaviour for inputs absent from this fixture.

### Observed timings

Each p50 below is the median of 15 observations. The empirical p95 uses the
nearest-rank definition; with only 15 observations it is the **same observed
value as the maximum**. No p99 is reported. Across-run CV is the sample
standard deviation divided by the mean of the **five per-invocation medians**,
expressed as a percentage; it is separate from variation among individual
calls. The raw summary also retains those five medians. Values are descriptive
observations, with no timing acceptance threshold or statistical confidence
claim.

**Render-call and packet handoff (milliseconds)**

| Phase | JSON arrays p50 | Sections p50 | JSON arrays p95 / max | Sections p95 / max | JSON arrays across-run CV | Sections across-run CV |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| initial | 310.070 | 205.731 | 367.780 | 233.187 | 3.2% | 4.9% |
| repeat | 5.781 | 1.194 | 7.780 | 5.113 | 5.2% | 12.1% |
| chrome-only | 153.763 | 52.622 | 187.640 | 62.226 | 7.4% | 6.8% |
| repeat-chrome | 5.738 | 1.136 | 9.144 | 3.389 | 11.8% | 2.8% |
| new-layout | 251.832 | 160.107 | 267.424 | 268.053 | 2.2% | 11.6% |
| repeat-new-layout | 4.510 | 1.303 | 6.743 | 5.689 | 6.7% | 7.9% |

**Production packet and GPU scene decoding (milliseconds)**

| Phase | JSON arrays p50 | Sections p50 | JSON arrays p95 / max | Sections p95 / max | JSON arrays across-run CV | Sections across-run CV |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| initial | 287.577 | 4.207 | 486.995 | 4.741 | 6.9% | 5.7% |
| repeat | 281.908 | 3.921 | 305.983 | 5.073 | 2.9% | 6.5% |
| chrome-only | 272.396 | 3.971 | 323.698 | 7.026 | 5.6% | 3.6% |
| repeat-chrome | 270.375 | 3.983 | 304.612 | 5.837 | 1.2% | 4.1% |
| new-layout | 278.593 | 3.551 | 293.444 | 5.970 | 2.8% | 8.1% |
| repeat-new-layout | 271.800 | 3.484 | 323.671 | 5.665 | 4.4% | 1.9% |

The initial median render-call time fell from 310.070 to 205.731 ms, and normal
decode from 287.577 to 4.207 ms, for this long-text fixture and host. An
identical repeated answer fell from 5.781 to 1.194 ms for the call and from
281.908 to 3.921 ms for decoding. The repeated answer still needs decoding on
each call in this harness. Chrome-only and width-changing requests retain
substantial rendering work; their section-mode median calls were 52.622 ms
and 160.107 ms. The packet transport improvement therefore does not remove
layout, chrome construction or rendering costs.

Several across-run call CVs exceed 5%, and the section-mode new-layout maximum
was 268.053 ms. These data support the measured header/decoder improvement;
they do not establish stable release latency or a mobile cadence target.
There was no installed iPhone, iPad, macOS or Android browser execution in
these measurements.

### Reproducible receipts

The five original runner directories are
`/workspace/scratch/8ef2949b0563/repaired-browser-measurements` and the same
path with suffixes `-run2` through `-run5`. Each contains the complete
`layout_measure.log` and `layout_measure.json`, recording command, exact engine
hash, host/source hashes, before/after host facts, exit status and log hash.
No failing-candidate receipt was overwritten. Their log SHA-256 values are:

| Invocation | Log SHA-256 |
| --- | --- |
| 1 | `e38fa529662d94dbc3179b115c6f4a78a4fb8e02c3f5214f1ad65860fa71cbfe` |
| 2 | `73f34b0ec5a6e0cd5e95dfa46f33d4abf70803e230ef4b72376478b32411f7b4` |
| 3 | `345e591375f9b62c0d7be37a92abf9f156aed35002d01662d4ecd5816102ac2c` |
| 4 | `0a7a73d796e259e8ae53a5334dc5019a6dd85fa9da88be04127cbf0b40eecb79` |
| 5 | `68e61b6fbfa42d9ec6bcb4baed4fd8579f342dc61e47f0d290ce564fb5c6809f` |

The derived 180-row collection and statistics are saved as `raw-rows.json`
and `summary.json` under
`/workspace/scratch/8ef2949b0563/browser-layout-sections/measurement-7e68e95`.
The exact repaired frame-check receipt remains in
`/workspace/scratch/8ef2949b0563/repaired-browser-validation/suite.log`.
The ordinary Cargo entry points remain:

```sh
# From the repository root, with FOAFNAUT_TEST_ENGINE naming the new exact-source
# engine and the normal shared-target, bounded-build environment already set.
cargo test --locked --manifest-path labs/demos/foafnaut/native-desktop/Cargo.toml \
  frame_tests:: -- --ignored --skip measure_binary_browser_layout_transport --test-threads=1

cargo test --locked --manifest-path labs/demos/foafnaut/native-desktop/Cargo.toml \
  frame_tests::measure::measure_binary_browser_layout_transport \
  -- --ignored --exact --nocapture --test-threads=1
```

## Optimised Rust host: five paired runs on the Settings engine

The final Settings engine at `7843b009088a929183503532935ca0d6c1a4c535`
passed all **85 applicable browser integration tests** after the two test-only
Settings fixture repairs described in [the Settings record](20261205-native-runtime-settings.md).
The exact library SHA-256 is
`542c315d99d712569a4d2103dce999026d59ee46b63a4ae41d5cefb7d8beb4ab`.
The five new paired measurements use that same production host and engine,
with Cargo's **release/optimised** profile and Rust 1.100.1. The only working
tree change was `document/runtime_settings_tests.rs`, SHA-256
`781eb5d7e40c5da5aed94a1e59c0f9a3fcf537c34271f3cec0aead1b4ca97d36`.
That file corrects fixtures and is not a production or measurement change.
All captured Rust source hashes remained unchanged throughout every run.

The host build took 95.09 seconds including the driver, then exited before
the isolated measurements began. The timing lock covered all five paired
invocations. No other project build or engine workload ran concurrently.
The Linux x86-64 host, fixture, viewports, alternating trial order and measured
endpoints are those specified above. It reported nine logical/affinity CPUs;
one-minute load before the ten layout/CSS invocations ranged from 1.39 to 1.65.
CPU quota, power and thermal state were not exposed. These are observations
in this container, without a display or GPU presentation.

There are again **180 layout rows, 15 per phase/mode**. Every packet byte count,
GPU word count and cache-work result matches the earlier table. The initial
header is 6,147,376 bytes with JSON arrays and 21,960 with binary sections;
the complete packets are 7,756,936 and 7,559,448 bytes respectively. The
header reduction remains 99.64%, while the total packet reduction is 2.55%.

Each timing p50 is the median of 15 observations. Nearest-rank p95 is therefore
the observed maximum; no p99 is reported. CV uses the five per-run medians,
not individual observations. The [retained measurement data](20261205-native-browser-optimized-measurements.json)
contains every layout row, source hashes, host facts and exact commands, as
well as the derived distributions. These measurements are a separate set
from the preceding unoptimised host results.

### Optimised render call and packet handoff

All times are milliseconds.

| Phase | JSON p50 | Sections p50 | JSON p95 / max | Sections p95 / max | JSON run-median CV | Sections run-median CV |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| initial | 307.825 | 202.657 | 477.919 | 337.567 | 8.1% | 2.0% |
| repeat | 7.658 | 1.195 | 9.499 | 58.942 | 7.2% | 16.6% |
| chrome-only | 150.979 | 51.039 | 261.795 | 97.488 | 1.7% | 9.4% |
| repeat-chrome | 7.489 | 1.159 | 10.335 | 1.412 | 8.8% | 3.6% |
| new-layout | 241.799 | 153.205 | 268.664 | 237.750 | 2.1% | 4.5% |
| repeat-new-layout | 5.728 | 1.224 | 15.222 | 1.380 | 12.6% | 2.4% |

### Optimised packet and GPU scene decoding

All times are milliseconds. This endpoint parses the packet and materialises
the scene; it does not submit GPU work or present a frame.

| Phase | JSON p50 | Sections p50 | JSON p95 / max | Sections p95 / max | JSON run-median CV | Sections run-median CV |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| initial | 37.454 | 0.165 | 95.724 | 17.177 | 11.9% | 30.1% |
| repeat | 34.957 | 0.135 | 264.240 | 0.659 | 31.6% | 16.0% |
| chrome-only | 34.827 | 0.176 | 60.792 | 0.241 | 9.0% | 9.6% |
| repeat-chrome | 34.198 | 0.105 | 172.266 | 0.141 | 2.8% | 13.4% |
| new-layout | 37.342 | 0.153 | 161.817 | 0.762 | 16.6% | 23.7% |
| repeat-new-layout | 35.654 | 0.096 | 100.091 | 0.182 | 10.1% | 20.1% |

The optimised host confirms a substantial reduction in typical layout transport
and decoding cost for ordinary long HTML. Initial normal decoding falls from
37.454 to 0.165 ms, rather than the much larger absolute times in the
unoptimised Rust harness. The initial render call falls from 307.825 to
202.657 ms. A new-width layout still takes a median 153.205 ms with sections,
and a chrome-only call 51.039 ms. Moving layout metadata does not remove those
engine costs.

The tail is not uniformly better. One section-mode repeated call took
58.942 ms, against a 9.499 ms maximum for the JSON comparison. It is retained
in run 2, trial 1, with `framesKept:1` and `layouts:0`; this measurement does
not establish its cause. The initial section decode also had a 17.177 ms
maximum despite its 0.165 ms median. These observations preclude a claim that
every latency improved or that repeated presentation meets a stable cadence.
No outlier was removed, and these call/decode intervals cannot be converted
into browser frame rate. Physical devices, displayed frames, scrolling and
end-to-end input latency still need their own measurements.
