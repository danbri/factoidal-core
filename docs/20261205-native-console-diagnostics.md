# Shared native Console diagnostic migration

This continues [migration item 10](https://github.com/danbri/factoidal-core/issues/1233)
and the [acceptance checklist](20261201-foafnaut-parity-acceptance.md). It recovers
the Console part of saved commit
`4cee95670f83b9cd2f717331fd0d4cf69585d87e`, reviewed against the current
`WebConsole.lean` rather than restoring the old branch's files wholesale.

## Statements before implementation

For arbitrary lists of prior Console entries and incoming diagnostics,
`WebConsole.freshDiagnostics` will produce at most as many entries as there
are incoming diagnostics. With no incoming diagnostics it returns an empty
list without constructing the lookup set. The existing
`WebConsole.State.record_bounded` continues to bound the retained Console to
`WebConsole.maxEntries`; `State.record_visibility` continues to preserve the
Console's open/closed state.

These are resource and state invariants of the Lean reducer. They do not
establish elapsed-time bounds, physical memory bounds, correct host session
ownership, complete historical Console parity, or installed browser behaviour.
The [theorem pipeline](https://github.com/danbri/factoidal-core/issues/513)
has been checked. This is limited progress towards bounded work; it does not
establish its full input-latency or host-contract obligations. No new pipeline
item is opened for this focused migration repair.

## Behaviour and boundary

The reference is `native_console.ts`: `addEntries` suppresses repeated System
diagnostics by `(feature, where, message)`, while `noteDiagnostics` preserves
absent optional fields and uses `warning` for absent severity. Repeated page
logs and exceptions remain distinct events.

Lean owns the key, filtering, text bounds, severity default and generated
Console page. The existing Rust `Console::record`/`Console::update` path
already sends `consolePage` requests and retains the returned state per tab;
this change requires no Rust policy or platform-specific implementation.
The same engine operation can be called by the iPhone, iPad and macOS hosts.
The reducer migration changes `WebConsole.lean`; it needs no Rust policy.
The existing desktop Console transport is
`native-desktop/src/console.rs`; sharing an engine operation does not by itself
establish that every platform's visible Console has been wired and replayed.

This slice preserves the current native policy: the last 500 entries, with
each text field limited to 2,048 characters. Keys use these stored, bounded
fields. The historical TypeScript host
instead stopped after the first 1,000 accepted entries and retained its seen
keys for the document lifetime. Here deduplication covers the retained native
window and the current batch. A diagnostic evicted from that window can be
recorded again. The broader retention comparison and visible two-tab replay
remain part of acceptance item 10.

## Checks

On 5 December 2026, the pinned Lean 4.33.1 toolchain built the exact checkout's
JSON imports with `lake build L4Factoidal.JSON.Parser L4Factoidal.JSON.Serialize`
(5 jobs). `lake env lean` on the absolute path of `WebConsole.lean` then
returned zero after the final source edit. Both commands ran with
`formal/lean4` as their explicit working directory, `LEAN_NUM_THREADS=2`,
`LEAN_STACK_SIZE_KB=16384`, and a 4 GiB virtual-memory cap. A 2 GiB cap prevented
Lake from creating its initial runtime thread before it reached source checks.

All 21 module guards passed, including the seven new guards for repeat
suppression, first-occurrence order, optional versus empty keys, default
severity, independent page logs and exceptions, isolated state and the public
JSON reducer roundtrip. `git diff --check` passed.

The compiler reported these axiom sets:

| Theorem | Axioms |
| --- | --- |
| `WebConsole.freshDiagnostics_no_incoming` | `propext`, `Classical.choice`, `Quot.sound` |
| `WebConsole.freshDiagnostics_length_le` | `propext`, `Classical.choice`, `Quot.sound` |
| `WebConsole.State.record_bounded` | `propext`, `Quot.sound` |
| `WebConsole.State.toggle_twice` | `propext` |
| `WebConsole.State.record_visibility` | none |
| `WebConsole.downloadEntry_severity` | `propext`, `Classical.choice`, `Quot.sound` |

The new lookup work is bounded by the retained state and admitted diagnostics
at the reducer; no-diagnostic turns bypass it. The complete branch engine and
headless transport regression subsequently passed, as recorded below.
Before/after browser timings and installed macOS, iPhone and iPad checks have
not run for this slice. No performance improvement or complete Console
acceptance is claimed. Compiler/runtime, JSON transport and the host's
per-document state ownership remain outside these proofs.

The two new theorems establish output length and the no-input identity, not
a general proof of key uniqueness or first-occurrence order. Those behaviours
are covered here by executable Lean guards and source inspection. The bounded
retention theorem also does not prove that two tabs cannot exchange state;
the visible two-tab isolation and return-to-document replay remains required
before acceptance item 10 can be closed.

## Follow-up transport regression

The branch also adds a real-engine regression in
[`native-desktop/src/console.rs`](../labs/demos/foafnaut/native-desktop/src/console.rs).
It drives the production `Console::record`
and `Console::show` adapters with two independent document states. It checks
repeat System suppression, repeated page logs and errors, the default
severity, absent optional location, generated per-tab Console source, and
state retained across close/reopen. It does not open a native window or
replace visible two-tab acceptance on the target platforms.

The complete engine build for clean commit
`e7f83b8b58415bdee803258e8b1551306af577b0` passed all 62 lab modules, both
hygiene ratchets and all 17 lab guard files. Its source witness, generated C,
library and 38 adjacent font assets were verified. The library used here has
SHA-256 `8c591649116033c7a87a7fab7536fcd1b95589ca926fdb52c9a8c17b0f0229a4`.

The first integrated run exposed a test-contract mistake: the test sent
`action:"close"`. `WebConsole.answer` supports native `record`, `download`,
`toggle` and `open` actions; an unknown action takes the historical direct
page-rendering path and therefore returns no native state. The browser's
actual menu/toolbar closes an open Console through `toggle`. The harness was
corrected to use that same action, retaining its assertions that the view
closes, all five entries remain stored, and reopening restores the view.
Neither the Lean reducer nor the production Rust adapter changed.

The corrected focused test passed: **1 passed, 0 failed** in 0.07 seconds.
The complete Cargo invocation, including incremental compilation, took
4.812 seconds. Its two repeated input batches produced one System diagnostic
and four separate page log/error events; a second document retained only its
own entry and generated source. These are headless test-suite observations,
not individual operation latency measurements or visible platform acceptance.

Run from `labs/demos/foafnaut/native-desktop` with the matching library:

```sh
FOAFNAUT_TEST_ENGINE=/absolute/path/to/libweb-render.so \
  cargo test --locked --offline \
    console::tests::console_deduplicates_system_diagnostics_and_retains_per_tab_page_logs \
    -- --ignored --test-threads=1
```

The focused run sent only `consolePage` operations. It remained valid against
the e7f83b8 engine while unrelated CSS-runtime startup changes were being
prepared in the Rust checkout; its Console Lean source was unchanged.
