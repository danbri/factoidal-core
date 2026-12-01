# Native Settings text size

[#1325](https://github.com/danbri/factoidal-core/issues/1325) restores the
text-size controls in Foafnaut 0.38.0. Native Settings renders the existing
A− and A+ controls and the 100%, 150%, 200%, 300% and 400% presets.
The old `run_html.ts` rule that a bare `:zoom` opens Settings now
resolves in `WebShell.nativeRouteAddress`. A size argument still sends
the existing zoom command through the trusted Settings route.
The Lean `textZoomAnswer` operation still interprets the commands, applies
the bounds and converts the amount to the current screen's backing scale.
`desktopZoomCommand_untrusted` proves that a link in an ordinary document
cannot issue this native preference.

The Rust host carries the current backing scale to Lean, applies the
returned text size and persists it through the existing browser profile
operation. The packaged probe exercises trust, bounds, reset, persistence
and restoration across scale changes. The existing shortcut probe checks
rendered output at a fixed backing scale. The live percentage readout
from the old Settings page still needs the current viewport values to
reach the Settings render request.
