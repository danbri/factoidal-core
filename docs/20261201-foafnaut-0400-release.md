# Foafnaut 0.40.0 release

Apple Silicon is the first desktop package for this release. The app
uses the Rust BubbleWrap host and the Lean BubblePopKit renderer.
Packaging checks the app signature and rejects the Deno standalone
section in its native binaries.

Lean supplies the Console toolbar route and allows link navigation
after the page's click handlers have had a chance to cancel it. Lean
also decodes linked CSS and classic-script responses and uses the
final stylesheet URL for nested imports, backgrounds and fonts.

Plain `foafnaut` selects the installed native release on Apple Silicon.
`foafnaut --bleeding-edge` selects the local native development build.
See the [desktop migration checklist](20261130-bubblewrap-desktop-ts-checklist.md)
for parity work and its acceptance checks.
