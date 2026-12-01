# AppKit accessibility in BubbleWrap

The native window asks Lean for accessibility information only after an
assistive client asks or VoiceOver is already on. The host uses the last
presented scroll position and sends Lean's roles, names, geometry, focus
and live announcements through the existing AppKit interface. A scroll
with unchanged layout updates the view offset and reuses the elements.
Changing the chrome can request a fresh tree even if the document layout
serial stays the same. A new renderer session retires the previous AppKit
objects, including objects a client has retained with the same DOM id.

The exact signed Apple Silicon preview renderer at `0eb20528f4f6` passed
the native source probe for an actionable button, fixed chrome, a scroll-only
reply and a replacement document. The AppKit source compiled with warnings
as errors. A separate offscreen AppKit probe checked the first client event,
same-page object reuse, scrolled press coordinates, fresh focus and refusal
of a press on a retired object with an id the new page uses. The existing Lean
accessibility rules are unchanged. This does not yet exercise live VoiceOver,
screen recording, input against a visible window, or inactive versus active
first-frame timings in the matching package.
