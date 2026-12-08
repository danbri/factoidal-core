# Particle Rex: the offline page

Particle Rex is the owner's own game. The owner gave this copy on 2026-12-07 as a zip
(`particle-rex/`), with this instruction, verbatim: "Save this rex game alongside our svg
animation. We will use it, as Chrome use theirs, for when the browser is offline. So it will
need a tiny bit of plumbing too. For now output fps and debug perf info into console- not so
much as to drown the console or slow the code down."

The browser shows it as the built-in page `foafnaut://offline` (in place of a document that
failed to load because the server could not be reached), and at that address when typed.
Work: https://github.com/danbri/factoidal-core/issues/1473.

The older copies in `labs/demos/foafnaut/pages/particle-rex*.html` are test inputs; they are
not changed.

## Files as received (SHA-256)

```
b8705bb6eb5fcb3d00d58367701218fcfcbc00642f4386a4c24c80b6d4804a4f  index.html (162,667 bytes)
5942e683778b0596ba0c8192c56e26c7a4f561672c6f3c380a01d5a52ad74d8f  fonts/silkscreen.css
e6c72ea4702249202bcdd79d3343057e4e25ef1f04e3fcffd8602ab53b40b4cc  fonts/silkscreen-latin-400-normal.woff2
5741b7f01a127f40ed70281fa2f686e8fc2cfe241930a120e4d1a1cebe78f995  fonts/silkscreen-latin-700-normal.woff2
5e647e94c4b72dc6c92dabfabb3c32225fbeff0f5f9e38db93c118b5bcb85d0c  fonts/OFL.txt
```

The four font files are not changed.

## Font licence

Silkscreen, by Jason Kottke, from https://github.com/googlefonts/silkscreen (the woff2 files of
the `@fontsource/silkscreen` package, Latin subset). Licence: SIL Open Font License 1.1, text in
`fonts/OFL.txt`.

## Edits to index.html

All edits are in the game's one inline script. They add performance lines on the console and
change nothing that the game draws or does.

1. Before `function frame(ms)`: three `Float32Array`s of 300 entries (frame intervals, script
   times, a copy for sorting), counters, `perfPick` (sorts a copy and gives a percentile) and
   `perfFrame(t0, t1)`. `perfFrame` puts the interval since the last frame and the script time
   of this frame in the ring, and keeps the largest of each. Each 5 seconds of running frames it
   writes one line:
   `particleRex fps=59.8 frame p50=16.7 p95=17.9 max=33.4 ms script p50=1.2 max=4.1 ms particles=312 frames=299`.
   `particles` is the length of the game's own `particles` array. Percentiles are of the last
   300 frames of the period; `max` and `frames` are of the whole period. While the menu is open
   (`menuOpen`) or the page is hidden (`document.hidden`) it writes nothing and starts a new
   period. Nothing is allocated for each frame; the sort and the string are made once each 5 s.
2. In `frame(ms)`: the end time `t1 = performance.now()` is read once; `frameMs` uses it as
   before; then `perfFrame(t0, t1)` is called. `t0` is the existing `performance.now()` at the
   start of the callback.
3. In `boot(d)`, after `resize()`: one line
   `particleRex start canvas=WIDTHxHEIGHT dpr=RATIO` (the canvas size in device pixels and
   `devicePixelRatio`).

SHA-256 of `index.html` after the edits:
`d11563ad3ff8798d07ddc6147b3788322321cfd4638609ee93819d1c7f6dc283` (164,475 bytes).

## Changes after receipt

2026-12-08. Owner, verbatim: "Also there is a level of Particle Rex where they are
flying/jumping/sliding across a hilly landscape, similar to the relaxing elation-exhileration
games like Tiny Wings and Dragon, Fly. Our version feels "off" I think because it doesn't honour
the dynamics of the emergent genre: it is never clear what player must do to pick up speed and
momentum. The rule is simple: if we press/touch while above a downslope, we accelerate. If we
press above an upslope, the opposite. [...]" and "Also on the weaker Android display at beginning
of first level the dino figure is too obscured by surrounding colours and sprites, it needs a
slightly stronger dark/light contrast outline."

Changes (rule, constants and sources: `docs/designissues/2026-12-08-particle-rex-slopes-dynamics.md`):

1. SLOPES level (mode `ski`) only: hold on a downslope adds speed, hold on an upslope removes
   speed, the player leaves the ground near a crest when the hill curves down faster than gravity
   pulls, landings are PERFECT, GOOD or BAD with a speed change, a word and particles. Speed is
   kept between 200 and 680 px/s. Tap to jump is removed; hold while rising starts a flip.
2. SLOPES terrain (`terrainAt`): runs of 2,400 px of 1 to 6 cosine hills of different lengths
   and heights, from the position only, growing over the first runs of each visit.
3. SLOPES obstacles: a bomb floats above the next crest in place of a bomb on the ground.
4. The `hint` of SLOPES: "HOLD ON DOWNHILL = SPEED · LET GO ON UPHILL = FLY".
5. Every level: a dark and light outline around the hero (`haloOf`, `swarm.halo`), one cached
   canvas for each hero sprite, one `drawImage` for each frame, no `shadowBlur`.

SHA-256 of `index.html` after these changes:
`60045580bb1406dec2518ea2c05f33c3f628b7ff0681003323462057c50d22ab` (169,159 bytes). No other file
pins the hash or the size of this page.
