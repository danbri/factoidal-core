# @foafos/textnaut

> ⚠️ **EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.**

A web browser for the terminal, on the Foafnaut engine. Needs Node 18 or later. Uses your [Deno](https://deno.com) if you have one; otherwise it fetches Deno once.

    npx -y @foafos/textnaut https://info.cern.ch/

![Textnaut showing the Foafnaut showcase page in a terminal: a coloured title bar, a heading panel, numbered links with one selected, and a status bar with the keys.](https://raw.githubusercontent.com/danbri/factoidal-core/main/npm/textnaut/media/page.png)

![The Textnaut help screen, listing the keys and a menu of 15 screensavers with a short description of each.](https://raw.githubusercontent.com/danbri/factoidal-core/main/npm/textnaut/media/help.png)

![Six Textnaut screensavers in a grid: colour plasma, a chequered tunnel, fire, a 4D Menger sponge, metaballs and a maze being carved.](https://raw.githubusercontent.com/danbri/factoidal-core/main/npm/textnaut/media/screensavers.png)

Or install it: `npm install -g @foafos/textnaut`, then:

    textnaut                     # a start page with links to try
    textnaut info.cern.ch        # a bare name opens https://, with a note
    textnaut --dump --width 80 page.html
    textnaut --screensaver

## Engine

Textnaut uses the native engine when it is installed. Otherwise it downloads the Wasm engine once (13.2 MB, checked by SHA-256).

- Linux (x86_64): `textnaut --install-native` downloads the native engine once, checks it by SHA-256 and keeps it in `~/.foafnaut` (or `$FOAFNAUT_HOME`); from then on Textnaut uses it. It needs only glibc, no other install. This package pins the release; `--install-native latest` takes the newest self-contained release instead, checked against that release's own build-info.
- macOS (Apple Silicon): Textnaut uses the engine from the managed native Foafnaut package (`npx -p @factoidal/core foafnaut --update`).

`--engine FILE` (or `TEXTNAUT_NATIVE=FILE`) uses a given library. `--wasm` forces Wasm. `--timing` shows which engine ran and how long each step took.

## Changes

- **0.1.7** pins the WebAssembly and self-contained Linux x86_64 engines from Foafnaut 0.40.0 (`937aabdccf2c`). On Apple Silicon, Textnaut prefers the managed BubbleWrap package.
- **0.1.6** pins the WebAssembly and self-contained Linux x86_64 engines built from the same Core commit as Foafnaut 0.39.0 (`79361b6b828c`).
- 0.1.5: pins the Wasm and the native Linux x86_64 engine of core 023a9ce12 (the release of `@factoidal/core` 0.38.0), with the speed work of 2026-11-26: canvas raster and calls, number to text in BubblePopJS, display list stages A and B.
- 0.1.4: pins the native Linux x86_64 engine, so `textnaut --install-native` installs a release checked against this package, and moves the Wasm pin to the same engine commit. 0.1.3 could no longer fetch its Wasm engine: the release it pinned was rebuilt, and its download no longer matched the pinned SHA-256 (Textnaut refused it, as it should). Releases are no longer replaced.
- 0.1.3: the engine of 0.37.0; the package carries all the host sources it needs.

## Keys

Arrows, `j`, `k`, Page Up, Page Down, Space: scroll. Number then Enter: follow a link. Tab, Enter: select and follow a link. `b`: back. `?`: help. `q`: quit.

## Licence

Apache-2.0. See `NOTICE` for the engine components.
