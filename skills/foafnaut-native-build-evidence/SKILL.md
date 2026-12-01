---
name: foafnaut-native-build-evidence
description: Diagnose BubbleWrap renderer, native package and installed-probe results from factoidal-builds. Use when reproducing a Foafnaut build failure or recording evidence for a Mac or Linux migration candidate.
---

# Verify one BubbleWrap candidate

Pin the full core SHA. Read the [Foafnaut brief](../foafnaut/AGENT-BRIEF.md)
for the landing gate and the [native desktop skill](../foafnaut-native-desktop/SKILL.md)
for package discovery. The renderer, signed app and installed probes may
use separate runs. Confirm the expected artefact, engine and host source
markers, checksums and applicable app signature. Record the probe roster
or fixture and the source from which the harness was built.

- A failed Mac renderer job may only print an exit code. Download the
  `build-log` artefact and search for Lean's `error(...)` forms as well
  as regular compiler diagnostics. Find the first failing module.
  A runner dependency failure can warrant an exact retry once the run
  is terminal. A source failure needs a checked correction.
- Before another expensive build, type-check the actual failing module
  and changed imports with the pinned Lean toolchain, memory cap and
  shared build lock. Use the explicit `formal/lean4` working directory.
  Restore any tracked inputs used by `include_str` in sparse checkouts.
  Build changed `.olean` files in an owned overlay. Lean can resolve
  modules from the first matching package prefix, so make unchanged
  dependencies visible in the same overlay.
- Batch focused probes on one exact package when practical. Identify a
  replay using an earlier signed engine and a newer harness by both
  sources. Source checks, installed checks and a physical trackpad or
  audio exercise each establish different parts of the result.

Record the exact run IDs and observed job states. An in-progress
workflow can already contain a failed producer. GitHub can refuse a
retry until the whole workflow is terminal. Leave other owners'
running jobs and worktrees alone.
