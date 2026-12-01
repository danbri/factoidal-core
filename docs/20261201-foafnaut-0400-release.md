# Foafnaut 0.40.0 release

Apple Silicon is the first desktop package for this release. The app
uses the Rust BubbleWrap host and the Lean BubblePopKit renderer.
Packaging checks the app signature and rejects the Deno standalone
section in its native binaries.

Lean supplies the Console toolbar route and allows link navigation
after the page's click handlers have had a chance to cancel it. Lean
also decodes linked CSS and classic-script responses and uses the
final stylesheet URL for nested imports, backgrounds and fonts.

The native host also carries Lean's decisions for keyboard scrolling,
text zoom, trackpad history, reopening closed tabs, per-tab favicons,
page selection, context menus and View Source. The Mac file panels
support opening selected files and saving the committed source. The
first frame of a script-free page can precede its images.

The Lean library includes the first JSON-LD and legacy HTML metadata
extractors and the pinned Schema.org 30.1 context. They preserve valid
results when a metadata block fails. The proposal for browser controls
and feedback is tracked in the [metadata worknote](20261201-web-metadata.md).

Plain `foafnaut` selects the installed native release on Apple Silicon.
Run `foafnaut --update` to install it. The exact signed browser passed
49 installed native probes. The standalone renderer uses the same core
commit, `937aabdccf2c`.
[Apple Silicon browser](https://github.com/danbri/factoidal-builds/releases/tag/build-937aabdccf2c-foafnaut-native-darwin-arm64) ·
[BubblePopKit renderer](https://github.com/danbri/factoidal-builds/releases/tag/build-937aabdccf2c-foafnaut-engine-darwin-arm64) ·
[Installed native tests](https://github.com/danbri/factoidal-builds/actions/runs/46626646359)

Factoidal 0.40.0 and Textnaut 0.1.7 are public on npm. Textnaut's package
pins the WebAssembly and Linux renderer builds from the marked core commit.
[Factoidal on npm](https://www.npmjs.com/package/@factoidal/core/v/0.40.0) ·
[Textnaut on npm](https://www.npmjs.com/package/@foafos/textnaut/v/0.1.7)

`foafnaut --bleeding-edge` selects the local native development build.
See the [desktop migration checklist](20261130-bubblewrap-desktop-ts-checklist.md)
for parity work and its acceptance checks.
