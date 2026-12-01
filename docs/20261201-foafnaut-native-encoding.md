# Default page encoding in native Foafnaut

[Settings acceptance](https://github.com/danbri/factoidal-core/issues/1298)
and [resource decoding acceptance](https://github.com/danbri/factoidal-core/issues/1333)
cover the 0.38.0 Encoding controls. The Deno window used
`WebState.encodingSetting` to normalise a chosen value, showed
`WebState.encodingChoicesHTML`, and passed that value and the system's
language to the Lean document decoder.

The native browser now uses those same choices and Lean profile operations.
A link must belong to the committed Settings document. The typed address
bar command also works. In a private window the accepted choice changes
the current browser process only. A profile loads the value before
initial navigation. Later top-level HTTP and local document reads use
the choice too. The decoder still gives BOM and declared encodings their
own precedence; the CSS and script resource decoder and local XSLT
stylesheet input remain on their existing paths.

Rust carries the canonical choice and locale strings into the existing
decoder ABI. It reads `LC_ALL`, `LC_MESSAGES` and `LANG` in that order.
When those variables are absent on a graphical Mac launch, AppKit supplies
the first preferred language from System Settings. If the platform yields
no language, the renderer retains its unknown-locale behaviour. Rust only
passes the language to the existing Lean selection and decoder.

`WebState.encodingCommand_untrusted` states that no selection effect is
returned when an input is neither typed nor from Settings. The route
also uses the existing `WebRoute.settings_only_from_document` theorem
with "encoding" in the protected command list. Correct origin and input
transport across the window boundary remain assumptions.

The installed-engine fixture tests choice, refresh, persistence, a new
browser engine, an external-page refusal, and HTTP/meta charset
precedence on Windows-1251 versus Windows-1252 bytes. Rust formatting
and Git whitespace checks pass. AppKit source passed Clang syntax
checking. The combined build still needs the fixture, theorem axiom output, and a visible Settings replay with the
existing non-UTF-8 resource fixtures. No timing result was taken.
