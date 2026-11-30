# Native form submission

BubbleWrap starts the existing Lean input session when document inspection
finds an enabled non-hidden form control, even when there are no scripts.
The host sends pointer input, committed text and editing keys, including
Enter. Lean keeps the form state and emits the already supported
`scriptSession.navigate` effect. Triggering input by a person in the
active browser window sends that effect to `shellRoute` as `form`, with
the committed document, document base, activation and number of tabs.

Lean routes an admitted GET through the ordinary destination handler.
For a new tab it asks the existing tab reducer and requires a person's
activation. The native host reuses the pending navigation slot and leaves
the query assembled by Lean. Scope for this slice is native-window key
and pointer input. POST and submissions originating in startup, timer or
frame turns remain follow-up work.

The Settings page has an optional `LWS storage root` input and Apply
button. The same capability controls its rendering and submit route.
When available, the visible field submits a GET to
`foafnaut:settings?pod=ENCODED_VALUE`, which the UA routes only from the
committed Settings page, with activation in the same tab. A field in a
web page cannot gain that authority by declaring a Settings base.
The effect carries `action: "storageRoot"`, the decoded `argument` and
`refreshSettings: true`. Blank means Built-in Guest for the backend.
The native capability stays off until the independently developed
pod endpoint consumer can validate and persist this effect.

The Lean routing module and its guards prove that an external document
cannot issue the Settings effect and that this native route emits no
POST target. Guards cover preserving the ordinary encoded GET query,
new-tab activation and capacity, exact decoding, blank input and
duplicate fields. The exact 6ca980373 Apple Silicon engine independently
accepted pointer focus, text and Enter on a scriptless URL field, returning
the expected percent-encoded internal target with no timer wake or page
script. Cargo's 22 unit tests, Clippy and the nine compatible packaged
engine tests passed. The exact form-routing wire and capability-dependent
Settings markup also passed focused Lean checks. The new combined form test requires the matching
renderer, where it also checks the input hint and new routing wire.
