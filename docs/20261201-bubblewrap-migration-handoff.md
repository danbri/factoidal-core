# BubbleWrap migration handover, 1 December 2026

The migration tracker had **9 of 48 cases verified and 39 open** at handover. Five of
its 44 linked issues closed during this pass: bundled Home (#1297), title and favicon
(#1326), external-app confirmation (#1329), tab lifecycle (#1294) and Find (#1296).
The four earlier verified cases are recorded in the acceptance checklist.
The last published stable version remains 0.40.0, core `937aabdccf2c`. Core main
was `3c589d405547`, including the earlier #1335 batch. The new candidate is open.
[Tracker #1233](https://github.com/danbri/factoidal-core/issues/1233) ·
[Acceptance criteria](20261201-foafnaut-parity-acceptance.md) ·
[0.40.0 release note](20261201-foafnaut-0400-release.md)

## Candidate and verification

- [Core PR #1336](https://github.com/danbri/factoidal-core/pull/1336) is ready for
  review at `e408c280638d5dbbe61e63557924e0daec34a95b`. It carries the startup
  splash, Lean CLI routing, EPUB and XML/XSLT, New Tab, SPARQL/Wasm, cookie
  persistence, key phases, pointer feedback, SVG timing and encoding Settings.
  The full patched `WebDocument` and six changed dependencies passed the
  focused local Lean check. Exact premerge passed six checks.
- The [required Linux run](https://github.com/danbri/factoidal-builds/actions/runs/46679719274)
  had passed fuel monotonicity and was still running at handover. The
  [Apple Silicon renderer run](https://github.com/danbri/factoidal-builds/actions/runs/46679718209)
  was queued. Resolve both by these run IDs before dispatching more jobs.
  Earlier Linux attempt `46673373857` had Ubuntu mirror download failures in
  two jobs. Earlier Mac attempt `46673469761` failed on splash type inference,
  fixed in the current source. Older grouped replay runs consumed the older
  sources and should be read against those commits.
- For the last completed acceptance, use the
  [X11 tab and Find receipt](https://github.com/danbri/factoidal-builds/actions/runs/46671355800),
  [external confirmation receipt](https://github.com/danbri/factoidal-builds/actions/runs/46670139741)
  and [matching signed Mac package](https://github.com/danbri/factoidal-builds/actions/runs/46650032049).
  The additional Find probe tested a queued reveal during a tab switch against
  the exact signed `0fd9e1fd8` renderer using a test-only harness change.
- [Builds PR #76](https://github.com/danbri/factoidal-builds/pull/76) carries
  the native Mac default-build work. The
  [grouped package workflow](https://github.com/danbri/factoidal-builds/tree/wip/1233-parity-installed-batch)
  checks matching source markers and includes the EPUB fixture and Guest ABI
  probe for later candidates.

## Saved branches

| Source | What is available and what remains |
| --- | --- |
| [Lean usability and storage batch](https://github.com/danbri/factoidal-core/commit/ae5cf6dfb38edbce961c657deeffde28069ebb8f) | Branch `wip/1233-desktop-parity-block-2-storage`. Normal Demos and Stress indexes, accessibility inspection, native script settings, EPUB chapter navigation with the full static preview preserved, zoom controls and bare `:zoom`, Console deduplication and private Guest storage. Also includes the focused Lean early-press, scroll look-ahead and animation pacing ports. The latter three need native wiring. The integrated package needs exact renderer and installed checks. |
| [Early and busy pointer input](https://github.com/danbri/factoidal-core/commit/eb4c650efcdef1d9ca22401290510c4ec44f16f0) | Lean keeps early presses FIFO and handles busy move suppression and ordered release/cancel. The separate pointer-queue branch is ahead of the early-press port already in the usability branch. A native event-ticket bridge is awaiting the owner's approval. |
| [Interactive graph queue](https://github.com/danbri/factoidal-core/commit/1de6991ce5ddd6c9bf6bc66a813e2df2323e7702) | Lean reproduces the old same-document coalescing rule. Desktop graph route and bindings remain open under #1303. |
| [Session and pod commands](https://github.com/danbri/factoidal-core/commit/48964031fc8ee3ef91698281c98bd84a9abb0a88) | Lean ports opt-in ordered tab reopening and the existing storage-root preference effect. Native save and restore hooks and remote pod transport remain open. |
| [Profile page cost](https://github.com/danbri/factoidal-core/commit/c17fcbe7e309b5eb87ac5f2668b2f97667798ef2) | The optimisation is also in the usability branch. In a local interpreted fixture, ten warm Bookmarks operations took 5,892 → 487 ms and History took 6,117 → 5,652 ms. Output hashes matched. Installed timings are pending. The proposed Guest attachment currently opens storage synchronously before first presentation and needs a startup review. |
| [Legacy Guest import](https://github.com/danbri/factoidal-core/tree/wip/1233-guest-deno-import) | `a9ba1e6f7` ports the offline import plan to Lean. The source-directory I/O proposal at `a4f922109` stays isolated pending Rust approval. Tests covered the old lock writer and C/Lean callback; installed import remains pending. |
| [Mac printing](https://github.com/danbri/factoidal-core/commit/c416fd45f) | Separate port with Lean paper geometry and raster bounds and proposed Rust/AppKit pixel transfer. The Lean module and readback against an older signed engine passed. Matched panel and PDF checks remain pending. Hold further Rust integration for explicit approval. |

## Priorities and outstanding scope

Resume by finishing the candidate's exact gate, then trace the historical
TypeScript case by case. Run the ordinary startup and Demos paths first, then
scrolling, first-frame input, accepted address display, loading, Stop and tab
switching. Settings, clipboard, Console, file panels, bookmarks and history are
next. The owner deferred broad desktop comparisons and requires express
approval for new Rust glue. The native shell's logic belongs in Lean.

The 39 open linked issues remain the authoritative remainder. Larger open
areas include WebGL/WebGPU, Canvas and audio acceptance, page fetch and worker
parity, WebSockets, HTTP/2 and connection reuse in Lean, guarded Tor settings,
physical Mac input and accessibility, and the older build-path removal. Source
ports and focused local proofs are recorded separately from closed acceptance.

ThinLTO was a separate experiment on the exact 0.40.0 Mac source. The
[signed package](https://github.com/danbri/factoidal-builds/actions/runs/46655826774/artifacts/15494679451)
passed [49 probes](https://github.com/danbri/factoidal-builds/actions/runs/46665239257).
Its renderer is 5.81% larger. The
[paired WPT run](https://github.com/danbri/factoidal-builds/actions/runs/46656282276)
had four running shards and no scores at handover. Local monitoring stopped;
the hosted run continues and production flags remain unchanged.

The reusable procedures are in [the TypeScript port skill](../skills/foafnaut-typescript-port/SKILL.md)
and [the native build evidence skill](../skills/foafnaut-native-build-evidence/SKILL.md).
