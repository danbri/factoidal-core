# Live link activation after page click handlers

The displayed frame identifies the link under the press. BubbleWrap forwards
that identity and the platform modifier bits when Lean dispatches a primary
click. Lean checks the identity against the click's activation target, runs
the handlers, and sends an href only when the matching element is still
connected, still has an href and the click was allowed. The host routes this
live href through the existing Lean shell operation. Scriptless and
middle-button links keep their existing path.

The checks for `releaseClick_default`, `releaseClick_unpressed` and
`releaseClick_cancelledLink` passed against the cached event-dispatch
interface with Lean 4.33.1 under the shared lock. Each axiom report lists
`propext`, `Classical.choice` and `Quot.sound`. The native host passed
Clippy and the signed-engine tab replay. The rebuilt package smoke test
checks that a Meta+Shift click cancels, a later handler's replacement href
is routed, and a removed href produces no navigation. Whole-engine build
and packaged smoke qualification remain pending.
