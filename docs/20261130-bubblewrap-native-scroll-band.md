# Lean wheel step for native page bands

A layered render with `nativeScroll:true` includes the clamped
`scrollPosition` and the initial composite placement in `nativeBand` as
`{token,offset}`. The document session retains the latest issued band's
logical geometry, physical viewport, device ratio and scroll limit.

The `nativeScrollBand` operation accepts the current token, the displayed
`scrollPosition`, signed backing-pixel `wheelMotion` and the matching viewport
and `zoomUnit`. Lean returns `reuse` with the clamped target and texture
offset, `render` with the clamped target if a new band is needed, or `stale`
if the receipt or displayed geometry cannot be matched. The operation runs
before layout. The host remains responsible for issuing the request for the
band it presented and for treating document, visual and device invalidations
as the end of that presentation. A receipt authenticates the geometry within
the document session.

The companion proofs state the scroll-limit bound and the fit of every
reusable offset. The focused guards cover two-direction clamps, a step that
leaves the band, stale token, stale position, size and scale, and the layered
reply with and without native scroll enabled. The shared Mac was close to the
4 GiB floor. Source whitespace checks passed and the Lean checks remain pending
until adequate space is available. No native presentation or latency
measurement is part of this checkpoint.
