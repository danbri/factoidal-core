# Binary layout sections for native browser frames

5 December 2026. Branch: `wip/bubblewrap-native-ui-reconciliation`.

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
formatting and all-target Clippy. A newly linked engine and the full
differential against this repair remain pending.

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
| Newly linked engine and full layout differential after signed-zero repair | Pending |
| Isolated transport measurement | Prepared and compiled, not run |
| Installed iPhone, iPad and macOS browser frame-rate/interaction acceptance | Not measured by this change |

The ordinary suite compiles the ignored harness but does not execute its engine
calls. The first exact-source layout engine exposed the scene-writer defect;
its partial suite result does not stand in for a completed repaired-engine
comparison.
After that 48/78 run, a separate ignored CSS startup-cost measurement was added
and passed all-target Clippy. It is not part of the measured transport results.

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
whole-answer reuse on repeated requests. There are no timing thresholds. Run
the measurement separately while other build and engine work is idle, and
record the exact engine hash and load conditions with its output. No timing
result is available yet.

```sh
# From the repository root, with FOAFNAUT_TEST_ENGINE naming the new exact-source
# engine and the normal shared-target, bounded-build environment already set.
cargo test --locked --manifest-path labs/demos/foafnaut/native-desktop/Cargo.toml \
  frame_tests:: -- --ignored --skip measure_binary_browser_layout_transport --test-threads=1

cargo test --locked --manifest-path labs/demos/foafnaut/native-desktop/Cargo.toml \
  frame_tests::measure::measure_binary_browser_layout_transport \
  -- --ignored --exact --nocapture --test-threads=1
```
