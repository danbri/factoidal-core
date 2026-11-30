# Lean requests bundled Foafnaut fonts

The Deno host supplied Noto Sans and the generic faces. Its fallback
preloader scanned raw HTML for characters and selected files using the Hub
coverage table. The Rust host initially supplied no faces, so the same
Lean layout used its built-in bitmap font on pages such as example.com.

`WebDocument` now derives bundled requests from decoded, connected DOM
text. The full plan includes CSS family resolution and the address
field's font. The requests name a file, family, SHA-256 and ABI mode.
The Rust package copies the generated file list and verifies the digest
before handing bytes to the engine. Font state remains per engine
session. The Deno worker uses the Lean fallback requests in place of
its source scanner. An explicit Deno `--font` override remains available.

External `@font-face` URLs use the separate Lean `fontFaces` and
subresource operations. The Rust desktop transport supports inline and
linked stylesheets. The Deno loader also handles imported stylesheets.
The Hub's JavaScript fallback preloader is tracked separately.

The prior Apple Silicon package's first-scene median was 176.02 ms
across 11 fresh processes. The new package needs a matched engine,
font-plan smoke, and visual checks on Apple Silicon and Linux x86-64.

Lean 4.33.1 requires the character predicate passed to `String.any` to
have an explicit type. The corrected module restores the existing
proofs for ASCII, empty input and catalogue order. Both font modules
compiled to C on Apple Silicon and all ten font request guards passed.
[Linux engine failure](https://github.com/danbri/factoidal-builds/actions/runs/46406627272) ·
[Apple Silicon engine failure](https://github.com/danbri/factoidal-builds/actions/runs/46406666898)

## Downstream inspection build

The native baseline failed to infer the JSON constructors in the inspection
reply. Build the typed font hint list before constructing the JSON object,
and name the JSON constructor in the script URL projection. The font hint
theorem and both document guards stay in the build.

With Lean 4.33.1, a focused extraction reproduced all three constructor
errors and passed six guards after the fix. It used the unchanged compiled
DOM, CSS and URL dependencies and the exact script discovery declarations.
The extraction replaced image, icon, import discovery and background queries
with empty replies. The complete renderer build supplies their own coverage.

[Linux baseline build](https://github.com/danbri/factoidal-builds/actions/runs/46420745965) ·
[Apple Silicon baseline build](https://github.com/danbri/factoidal-builds/actions/runs/46420744870)
