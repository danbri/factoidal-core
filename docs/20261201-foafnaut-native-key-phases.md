# Native trusted keyboard phases

[Trusted key-phase migration](https://github.com/danbri/factoidal-core/issues/1316).
The AppKit and SDL bridges already emit physical key-down, repeat, key-up,
committed Unicode scalars and focus loss. The native host had forwarded
whole presses for a subset of those events. The 0.38.0 host used the phase
API, including repeat and a release when the window loses focus.

`WebScripts.nativeKeyPlan` now owns the association between a physical key
and the character or named key the page received. It reuses the existing
trusted `WebDriver.HostKeys` actions. The engine handles repeats with the
same held-key state used by WebDriver, distinguishes additional committed
scalars, and ignores the duplicate text event for a named Space key.
A session retains at most 64 physical identities. When full, a new named
key is a complete press, so every admitted down can still be released.
The engine releases the recorded keys on focus loss. A foreground tab
change requests release from the previous tab's own session.

`WebScripts.nativeKeyPlan_focusLoss` states that a focus-loss transition
empties the physical-key table for any existing table. Its axiom report
and executable guards are in the source. The packaged replay takes the
baseline Particle Rex key listener and sends the bridge event format
for down, repeat, up, Shift and focus loss. The Rust change forwards raw
window input in `native-desktop/src/main.rs`, remembers the engine's
held-key receipt for scheduling release, and removes the superseded
whole-press routing from `native-desktop/src/navigation.rs`.

Rust formatting and diff checks passed. The Lean proof, packaged replay,
real input and before/after timings await the combined build. Physical
composition and tab focus still need a visible replay, as do the remaining
page click cancellation and script-opened tab activation cases.
