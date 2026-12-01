# BubbleWrap primary link clicks

Checklist item 30 in the [desktop migration audit](https://github.com/danbri/factoidal-core/blob/19c333e65/docs/20261130-bubblewrap-desktop-ts-checklist.md#post-release-audit-of-0390)
covers page pointer events and default actions. BubbleWrap used to start native
navigation on release before the page script received its click. BubblePopJS now
returns a one-shot `clickDefault` reply. The existing default link action for a
scripted primary click, including a link opened in a new tab, waits for that
reply. An admitted form navigation from the same turn takes precedence. A page
without a script session continues along its existing link path.

`PageEvents.Engine.releaseClick_default` states the relation between the
dispatched event's cancellation result and the reply. The
`releaseClick_unpressed` theorem covers a release with no matching press.
The native smoke probe checks the reply across a release without a press, a
canceled click, a later allowed click, and a move. A packaged visible-window
replay is needed to check the Rust effect, including the absence of a request
for a canceled click.

The current action still uses the link from the displayed frame. A handler
that changes or removes the link needs a decision using the post-dispatch DOM
in Lean. Middle-button event dispatch and trusted pointer modifiers remain
under the same checklist item.
