# Tor process isolation in Settings

The desktop Settings page asks the built-in engine to place the Tor
process isolation note after Sound. When enabled, the current Tor
worker shares the browser's host process. Separate process isolation
from page JavaScript and page WebAssembly is planned. The note now
also describes Foafnaut’s limited Tor privacy assurances. The renderer
build explicitly refreshes the Lean Tor Settings module before compiling
the document entry point.
[Tor tracking issue](https://github.com/danbri/factoidal-core/issues/1060)

The Settings text check requires exactly
`this is not an anonymity-preserving Tor browser`. The kernel-checked
`accepts_iff` theorem characterises the accepted input. Guards check
the spelling, capitalisation, whitespace and former phrase. The
current desktop Settings page has no Tor enable control. The test
command-line transport flag is separate from this text check.
