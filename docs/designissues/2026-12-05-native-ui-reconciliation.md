# Native UI migration integration

Continue #1233 and #1338 on the existing native browser, including iOS and iPadOS. Do not create another browser or replace the existing UI with a reduced demo. Lean owns browser decisions and UI; Rust is permitted for necessary I/O, ABI transport and GPU execution. No production TypeScript dependency or host-side copy of web semantics.

## Baseline

PR #1336 is merged (da335e65366b2311f0d241986d3a7268102c08ae). The December 1 handover counts (9/48 verified) are historical; reconcile every case against current main and exact installed receipts before changing status. Preserve the full acceptance checklist.

## Integration order

1. Compare saved early-pointer, scroll look-ahead and animation pacing ports (ae5cf6dfb38edbce961c657deeffde28069ebb8f, eb4c650efcdef1d9ca22401290510c4ec44f16f0) against current main. Reuse only missing work. Wire native input and scrolling through Lean decisions, preserving FIFO, cancellation and first-frame input.
2. Bring the phone's binary packet, timelineMs, compositor layers and wake/idle behaviour to the existing native browser path. Share the packet decoder and layer request/reply handling between desktop and iOS rather than copy them. Keep native scroll, shell, selection and resource fields intact. Separate host monotonic time from interpreter budgets.
3. Resume remaining #1233 UI cases: startup, navigation, Stop, tab switching, settings, clipboard, Console, panels, bookmarks/history, session restoration and other open cases. Recover saved Lean implementations before writing replacements. Platform adapters execute effects only.
4. Use the existing iOS browser and macOS browser for installed checks; iPadOS viewport/orientation checks are separate. The ident is ordinary URL-loaded content, not a special renderer mode. No autoplay exception for untrusted content.

## Gates

- Exact-head Linux build and premerge; target SDK builds and installed checks separately. No claims from skipped tests.
- Differential traces against historical TypeScript behaviour and common native requests, including scroll, input, navigation and tab lifecycle.
- Compare bundled demo and URL-loaded ident with the same payload digest, engine revision, viewport, resolution and activation state. Report first play, replay, audio, p50/p95/p99/max frame times, missed deadlines, memory and thermal state. The reported 55 Hz is a target pending reproduction, not a verified baseline here.
- Multiple unrelated HTML/SVG pages, plain versus composited pixel checks, no page-specific code in engine or shaders. Preserve origin, resource and session security.
- No new Lean proof escape hatches; keep existing proof and resource-bound gates.

## Status

Planning record only. No source migration or build has been completed by this branch's initial commit. Check shared-machine coordination before builds; do not duplicate another worker's changes. No merge or release authorised by this record.
