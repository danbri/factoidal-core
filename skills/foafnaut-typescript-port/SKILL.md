---
name: foafnaut-typescript-port
description: Migrate a historical Foafnaut Deno browser behaviour from TypeScript to Lean in the BubbleWrap desktop host. Use for source inventory, reducer ports and tracking installed acceptance.
---

# Port a Foafnaut TypeScript case

Read the [Foafnaut brief](../foafnaut/AGENT-BRIEF.md) and the
[migration checklist](../../docs/20261130-bubblewrap-desktop-ts-checklist.md).
Start at the historical executable entry point. For #1233, use tag
`v0.38.0` for behaviour and the shipped `bd0d78dd12ff` audit for its
separately recorded inventory. Use `git show TAG:PATH` and the
[whole-tree inventory tool](../../tools/foafnaut-typescript-audit.py)
when complete source coverage is requested. Follow the old function's
callers and fixture, including shared modules outside the desktop folder.

1. Identify the browser decision and its existing Lean operation. Give
   any remaining decision to that operation or a Lean reducer. The native
   boundary supplies OS events, device timings and bytes. Follow the
   owner's current approval instructions for new Rust glue.
2. Carry over the old edge cases as focused checks and prove the
   properties the host relies on. Examples include press ordering while
   a first frame is pending, asynchronous document ownership and
   reuse of scroll bands only for the matching layout generation.
3. Record the old file and function, new Lean operation, native caller
   and exact evidence. A checked reducer, a wired caller and an installed
   replay are distinct results. Cite the tracker acceptance criterion
   before closing a subissue. Record deferred comparisons as deferred.

For responsiveness, start with work that can delay first paint or input.
Check whether the old rule compensated for a Deno-specific blocking API
before carrying it over. Use focused cold-start, scroll or pointer checks
when the timing would change the next action.

For the common native browser reconciliation, start with
[the integration design](../../docs/designissues/2026-12-05-native-ui-reconciliation.md)
and [the shared-core evidence](../../docs/20261205-native-browser-core.md).
The [source audit](../../docs/20261205-native-ux-coverage-audit.md) preserves its
pre-repair findings and links subsequent input, CSS and resource repairs.
Keep source migration, matching-engine checks and installed acceptance separate;
the existing iPhone/iPad browser is part of this reconciliation.
