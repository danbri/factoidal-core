# Browser compositor: runtime and comparison results

5 December 2026. Candidate engine and host source:
`249f90d0fad4123609d9a3a1367f6c06543a7ec6`, tree
`1301fe624cd90243aa7524b4ad2edde1f6a760ac`. This is a checkpoint on
`wip/bubblewrap-native-ui-reconciliation`,
<https://github.com/danbri/factoidal-core/pull/1437>.

## What this changes for the browser

The browser's native hit-token request previously forced supported animated SVG
pages onto the plain rendering path. Removing that fallback alone would have
lost browser chrome, page clipping, scroll placement and frame metadata. The
candidate composes those parts in Lean, retains their complete view identity,
and sends both plain and composite replies through the same browser finalisation.
An SVG target may be part of an ordinary HTML page with text and HTML links.

Desktop and UIKit now share checked frame dispatch and presentation ownership.
An engine-generated repeated frame can skip drawing only when the renderer has
a matching successful presentation. A missing drawable, changed session,
resized surface or invalidated picture cannot masquerade as a shown frame.
The host retries a refused compositor request once from the frozen original
request, preserving input and time. Selection, Find and splash retain explicit
plain fallback and can return to composition when cleared.

The [implementation and theorem record](designissues/2026-12-05-browser-compositor-integration.md)
describes the code and proof boundaries. Pure HTML transforms still use full
layout. SVG hyperlinks remain an unsupported-source case; the positive link
checks use real HTML anchors. These limits are represented in the fixtures.

## Source-matched engine and browser tests

[The complete validation receipt](20261205-browser-compositor-validation.json)
retains the source witness, build log, runtime log, failed controls, phone source
closure and native compiler job results.

| Gate | Executed result |
| --- | --- |
| Native engine build | All 20 lab test roots; both existing hygiene gates with unchanged counts; 16 CPU raster checks; HTTP and streaming lifetime checks; native linkage and default/status smoke checks pass. |
| Engine-backed browser suite | **87 passed, 0 failed**, 35.179 seconds wall time, 228,308 KiB `RUSAGE_CHILDREN` maximum RSS (not a simultaneous tree peak). Null audio sink. No GPU or measurement cases are counted in this suite. |
| New browser-compositor runtime cases | 68 plain/composite comparisons across two sources, two scales and 17 stages; 26 mixed SVG composites. Browser metadata, layout sections, native and inline link results, marks and resource fallback/recovery pass. |
| Host refusal and retry | Real engine packets exercise the production retry boundary. Exactly one plain retry keeps frozen request fields; only the final reply supplies its token. A second refusal propagates without a third render. |
| Ordinary Rust checks | 54 core, 33 renderer and 49 desktop tests pass; all formatting and all-target Clippy checks pass. |
| Native compiler CI | iOS device/simulator Rust targets and both UIKit SDK syntax checks; macOS core/Metal renderer/desktop; Linux core/Vulkan renderer/desktop and Android shared-core/renderer compilation pass. |
| Phone source collection | 93 collector checks pass. All 50 required and one optional file in the exact published closure match the reviewed sources, without a desktop dependency. All four consumer lockfiles are unchanged. |

The native build took 365.135 seconds and reused 682 unchanged native C objects.
It verified 2,835 tracked Lean/prelude inputs, 708 witness source files, 693
generated C files and 38 font files. The shared library is 84,966,880 bytes,
SHA-256 `d90cb70e60f62982f9d8bc67c16621404930707fdeb228549422ee59f097b00c`.
This identifies local test-engine bytes; no binary is committed or released.

The exact-source compiler run is
<https://github.com/danbri/factoidal-core/actions/runs/47571442728>.
Compilation and source collection do not establish application linkage,
installation or execution of UIKit callbacks. Local GPU execution remains
unavailable: the actual Vulkan probe failed to obtain an adapter. No GPU pixel
result, physical sound or installed frame cadence is inferred from these gates.

## CPU picture comparisons

[The complete CPU comparison history](20261205-browser-compositor-cpu-checks.json)
retains the first quick pass, the failed first full run, the targeted resource
check and the fresh complete baseline/candidate runs. Under the corrected
resource protocol, **each engine passes all 122 frame pairs**, all 12 eligibility
renders and both unsupported-SVG-link diagnostic controls. The baseline takes
93.859 seconds and the candidate 152.639 seconds including CPU reference
rendering/comparison; those elapsed times are not render-call benchmarks.

The candidate contains **58 actual composite comparisons**: 22 mixed HTML/SVG,
22 standalone SVG and 14 shell-free phone frames. It also passes 20 explicit
marks fallbacks, 22 pure-HTML layout fallbacks and 22 static-HTML fallbacks. The
baseline has only the 14 phone composites; its 44 otherwise eligible browser
frames retain the separately labelled native-token fallback.

The unchanged picture criterion is no pixel above channel difference 64, at
most 1% of pixels above 8 and no missing rasters. The candidate's maximum
channel difference is **61**. Its worst fraction above 8 is **0.009942**, or
**0.9942%**, on the mixed HTML/SVG loading-indicator frame at 1×. That passes but
is close to the existing 1% limit, and is not pixel-perfect equality. Exact
layout-section, browser metadata and current/previous shown-token hit checks
pass independently of that pixel tolerance. GPU/device pictures remain open.


## Five paired measurements

[All phase tables](20261205-browser-compositor-measurements.md) and
[raw requests, observations and worker receipts](20261205-browser-compositor-measurements.json)
retain **five actual alternating before/after pairs**, ten logical runs and
**6,600 measured render calls**, with 660 calls per run and 3,300 per engine.
Every workload/scale/mode/engine group contains 165 observations. Source,
fixture, helper, library and font identities stay fixed; both libraries use
an explicit two-worker native pool. The complete series takes 79.729 seconds.

The baseline is the verified `7843b009` library, SHA-256
`542c315d99d712569a4d2103dce999026d59ee46b63a4ae41d5cefb7d8beb4ab`;
the candidate is the source-matched `249f90d0` library above. In the following
steady-state rows, both columns request the compositor. The old browser SVG
cases take their documented plain fallback; the candidate cases actually
composite. HTML transform/static controls retain fallback, and both phone
controls composite. Browser rows sample animation before the first shell
mutation; the phone row covers its complete no-shell sequence.

| Workload | Scale | Samples per engine | Before p50 / max (ms) | Candidate p50 / max (ms) |
| --- | ---: | ---: | ---: | ---: |
| HTML transform, full layout | 1× | 35 | 3.714 / 4.990 | 3.858 / 5.053 |
| HTML transform, full layout | 2× | 35 | 5.260 / 6.411 | 5.540 / 7.058 |
| Mixed HTML/SVG browser | 1× | 35 | 3.808 / 4.713 | 0.981 / 1.975 |
| Mixed HTML/SVG browser | 2× | 35 | 5.783 / 7.004 | 1.280 / 1.656 |
| Standalone SVG browser | 1× | 35 | 3.055 / 6.980 | 0.736 / 1.034 |
| Standalone SVG browser | 2× | 35 | 4.875 / 5.869 | 1.010 / 1.537 |
| Existing shell-free phone control | 1× | 160 | 0.275 / 8.303 | 0.266 / 2.455 |
| Existing shell-free phone control | 2× | 160 | 0.291 / 1.751 | 0.285 / 1.432 |
| Static HTML control | 1× | 35 | 0.076 / 0.157 | 0.075 / 0.148 |
| Static HTML control | 2× | 35 | 0.090 / 0.188 | 0.082 / 0.204 |

These are CPU render-call observations on this Linux host. The timer includes
Python request serialisation and the ctypes/native call. It excludes packet
copy/free/decoding, CPU picture comparison, startup, font IO, GPU work and
presentation scheduling. Separate wrapper wall/CPU observations are retained.
The five-run design and raw samples support the reported empirical statistics;
there is no p99, installed cadence, universal latency or 55 Hz claim.

### Costs retained alongside the steady gains

Changing the view costs more in the supported browser compositor cases. At 2×,
the mixed HTML/SVG loading-B mutation rises from **5.522 to 12.007 ms p50**,
with maximum **6.248 to 14.837 ms**. Its loading-A return rises from 5.954 to
10.754 ms p50, and its scroll mutation from 4.143 to 9.752 ms. These measurements
identify a chrome/scroll invalidation cost to profile; they do not isolate the
responsible function. There are only five observations for each initial or
mutation cell, so the reported empirical p95 is also that cell's maximum.

Other tails remain in the complete data: standalone SVG at 2× has initial p50
10.146 to 11.577 ms and maximum 10.478 to **26.027 ms**. The candidate plain
mixed-page path at 1× has a **27.350 ms** maximum after returning to loading-A.
HTML-transform fallback at 2× has steady p50 5.260 to 5.540 ms; its steady-scroll
maximum rises from 8.051 to 10.129 ms. Static HTML has small steady costs but
its 2× initial p50 rises from 10.018 to 10.936 ms and scroll-mutation p50 from
3.893 to 4.657 ms. Thus the measurements do **not** establish zero overhead on
unaffected pages or uniformly lower latency. These costs remain work before
any broader performance acceptance or merge claim.


## Resource failures and corrections

The first full browser suite under a newly added 8 GiB virtual-address cap
crashed at the audio permission case after eight tests. The previous verified
engine reproduced the same failure with the existing 85-test suite under that
cap. The audio case alone passed with both engines. Neither the audio fixture
nor the audio/shim source changed in this compositor integration.

The unchanged candidate suite passed 87/87 with the preceding successful suites'
unlimited address-space setting. Its child rusage peak was 228,308 KiB. An outer
monitor intended to guard resident memory recorded only 856 KiB and one thread,
so that monitor did not establish a bound on the test process tree. Its original
receipt is retained with this qualification. The precise capped-run crash
mechanism was not stack-traced; baseline reproduction establishes a resource
confounder, rather than proving a compositor defect or proving the absence of
all possible audio defects.

The initial candidate quick picture check passed 15/15. Its full isolated run
passed 97 of 99 attempted comparisons out of 122 planned. Two CPU comparisons
could not allocate a 14.6 MiB NumPy array while virtual memory approached the
same 8 GiB cap; 23 later samples in those two failed workers were not attempted.
All 12 eligibility renders and both unsupported-SVG diagnostics completed.
Those failed runs are preserved, not combined into a full passing run.

The harness set `LEAN_NUM_THREADS=2`, but the native shim reads
`FOAFNAUT_LEAN_THREADS`. The earlier runs therefore used the default six-worker
pool. Both source-matched libraries use the identical shim. The corrected
harness explicitly requests two native pool workers before loading either
engine and records the relevant environment and whole-process thread count.
The latter includes any additional runtime/library threads; two pool workers
is not a total-thread limit. The 8 GiB cap, fixtures, startup plans, pixel
criterion, exact metadata comparisons and complete sample counts are unchanged.
The fresh full matrices and paired measurements use this corrected resource
protocol. They are not presented as production-device scheduling results.

## Next integration priority

The common renderer is now substantially better exercised. The next browser
migration milestone should make the existing mobile surface consume the same
loaded-document startup, turn observation and displayed-frame input lifecycle
as desktop. `native-core` already supplies Browser, runtime plans, document
inputs, presentation state and loading tickets; their orchestration still lives
in desktop `main.rs`, while the current native UIKit view starts sessions and
forwards touch actions through its own path.

A bounded first slice is supplied HTML plus a base URL through the existing
view, with static pages remaining session-free, lazy input startup preserving
the first event, ordered touch cancellation, displayed-token ownership and
document replacement rejecting old work. Follow it with ordinary URL and
resource loading through the shared cookie-aware continuation, final CSS,
deferred images, Stop and replacement navigation. This is a next-step proposal,
not completed mobile integration.

Retained typed HTML fragments remain the subsequent rendering extension. Their
paint, boxes, glyphs, links and scroll geometry must change together, preserving
transform-induced containment. The existing record describes that contract.
The full historical acceptance register remains open where installed evidence
is absent. The reported 55 Hz phone-demo result has not been reproduced in the
integrated browser here.
