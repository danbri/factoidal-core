# BubbleWrap tabs

The first tab slice covers the tab strip, its narrow-window cycle button,
keyboard commands, the committed document's title, and links that Lean
classifies as foreground or background tab gestures. The new-tab command
opens an independent `about:blank` session and focuses the address field.
Closing the last tab closes the window, matching the 0.38.1 desktop command.
Closed-tab reopening, the richer start page, favicons, script-driven title
updates and explicit link/form targets are follow-up work.

`WebHistory` computes an open, select, remove or window-close plan. The
existing `command`, `shellHit` and `linkGesture` replies carry that plan.
The desktop keeps engine sessions, documents, address editors, script wakes,
pending loads, and history independently for each tab. It applies the indices
from Lean and returns the active index and bounded titles to the existing
Lean renderer. Inactive tabs retain their session state. Their script and
queued navigation work resumes when selected. A background link adds its own
load without replacing the current document. The engine bounds a strip to 32
slots and bounds each requested title to 256 characters.

The standalone pinned Lean toolchain checked these properties under the
shared lock. `WebHistory.openTab_atLimit` and `WebHistory.selectTab_in_range`
reported `[propext]`. `WebHistory.openTab_active_bound` and
`WebHistory.closeTab_active_bound` reported `[propext, Quot.sound]`. These
properties cover the pure plan's indices and refusal at the tab limit. Eight
closed-value guards test background insertion, selection, the narrow toggle,
invalid indices, and close behaviour. The compiled Rust tests and separate
matching-engine fixture exercise the host side. Window presentation and
physical input need an exact desktop package and a shared desktop lease.

The single-tab application still has one engine session, and the host rebuilds
tab metadata only on its dirty chrome path. The pre-change and post-change
interactive frame timings remain to be measured on the same packaged build
and fixture.

[Native host umbrella](https://github.com/danbri/factoidal-core/issues/1233)
