# Particle Rex SLOPES: the dive rule, and the hero outline

Date: 2026-12-08. Page: `tools/ios/pages/particle-rex/index.html` (the offline page of Foafnaut,
`foafnaut://offline`). Work: https://github.com/danbri/factoidal-core/issues/1473 (iOS browser,
offline page).

## Owner request, 2026-12-08, verbatim

> "Also there is a level of Particle Rex where they are flying/jumping/sliding across a hilly
> landscape, similar to the relaxing elation-exhileration games like Tiny Wings and Dragon, Fly.
> Our version feels "off" I think because it doesn't honour the dynamics of the emergent genre: it
> is never clear what player must do to pick up speed and momentum. The rule is simple: if we
> press/touch while above a downslope, we accelerate. If we press above an upslope, the opposite.
> Although lacking physical realism it feels fluid and underdtandable and game mechanics are
> driven by the varying heights and lengths of the hills and the ikpact that has on decisions.
> Search for gamer analysis and gamedev perspectives."

> "Also on the weaker Android display at beginning of first level the dino figure is too obscured
> by surrounding colours and sprites, it needs a slightly stronger dark/light contrast outline."

## Sources

Letters refer to the questions: (a) press over a downslope, an upslope, in the air; (b) launch;
(c) landing feedback; (d) hill generation; (e) speed limits.

- https://www.kodeco.com/2722-how-to-create-a-game-like-tiny-wings-with-cocos2d-2-x-part-2?page=2
  (Cocos2d and Box2D tutorial). (a) While a touch is held, a constant downward force acts on the
  body (`ApplyForce(5, -50)`), on the ground and in the air. (e) A minimum velocity
  (`minVelocityX = 5`, `minVelocityY = -40`) so the body never stops or falls too fast.
- https://www.kodeco.com/32958/how-to-create-a-game-like-tiny-wings-with-cocos2d-2-x-part-2
  (same tutorial). (a) The held force makes the body go down the hill fast, and the speed carries
  it up and off the next hill; a steeper slope gives a higher flight. Gravity -7 m/s², a little
  less than Earth gravity.
- https://www.kodeco.com/3888/how-to-create-a-game-like-tiny-wings-part-1 (same tutorial, part 1).
  (d) Hills come from key points; the first version uses random heights and the article says
  that this gives hills that are too big or too small, and too little variation in length.
- https://emanueleferonato.com/2011/07/27/create-a-terrain-like-the-one-in-tiny-wings-with-flash-and-box2d-scrolling/
  (Flash and Box2D tutorial). (d) Each hill is a cosine of fixed width (640 px) with a random
  amplitude (0 to 100 px); new hills are added at the right edge and removed at the left.
- https://www.pocketgamer.com/tiny-wings/touching-the-sky-tiny-wings-tips-and-hints/ (player
  guide). (a) "touch the screen while descending and let go when ascending". (c) A perfect slide
  shows a notice at the bottom of the screen; three in a row start Fever mode. (d) A gradual
  slope makes a perfect slide easier; a steep hill throws the bird higher.
- https://www.imore.com/tiny-wings-top-10-tips-tricks-and-cheats-help-you-fly-higher-and-nest-faster
  (player guide). (a) After a bad landing, hold until you face down a hill. (d) The hills of an
  island are generated again from time to time and become less regular after the third island.
- https://www.commonsensemedia.org/app-reviews/dragon-fly (review of Dragon, Fly!). (a) Tap and
  hold at the top of a hill to push the dragon down, release just before the bottom for the
  largest "swoosh".
- https://www.pocketgamer.com/dragon-fly/review/ (review). Dragon, Fly! uses the Tiny Wings
  formula.
- https://www.videogamer.com/reviews/tiny-wings-review (review). Success comes from judging
  distance and momentum; a good landing pushes the bird forward at high speed.
- Search result extracts of community guides (pages not opened, so not cited by URL): (c) a
  landing on an upslope loses the momentum; a "great slide" goes through a valley with no loss of
  speed.

No source gives Tiny Wings' own constants. The rule below comes from the stated behaviour only.
No code or art of those games or their clones is copied.

## The rule as implemented (mode `ski`)

Let `sl` be the terrain slope dh/dx at the player (negative: downhill), `v` the player's
horizontal speed (it is the scroll speed of the level), `held` true while the screen is touched.

On the ground, each frame:

```
a = -sl * SG - v * DRAG
if held: a += (sl < 0) ? -sl * DIVE : -sl * BRAKE
v = clamp(v + a * dt, VMIN, VMAX)
```

Launch: the player leaves the ground where the hill curves down faster than gravity pulls,
`-h''(x) * v² > G_eff`, with `G_eff = G + (held ? GH : 0)`. So a release near a crest throws the
player along the slope tangent with its speed; holding keeps it on the ground. More speed gives
an earlier launch on a steeper part of the slope, so a higher flight.

In the air: `vy -= G_eff * dt`, `v -= v * AIRDRAG * dt`. Holding in the air is the dive (heavier
fall). Holding while rising starts a flip; a started flip turns on to the next whole turn.

Landing, after at least 0.25 s in the air, with `d` the angle between the flight direction and
the slope:

- PERFECT: downslope (`sl < -0.08`), `d < 0.35` rad, flip complete: `v = v * 1.06 + 25`, a ring,
  6 star particles, the word "PERFECT" (with the count of perfect landings in a row), the treat
  sound, score `25 * streak`.
- GOOD: `sl < -0.02`, `d < 0.6`: `v += 10`, the word "GOOD", 4 white particles, score 10.
- BAD: upslope (`sl > 0.06`), or `d >= 0.6`, or a flip not complete: `v *= max(0.6, cos d)`
  (and 0.8 more for an open flip), 6 grey dust particles, the streak ends.
- Other landings: `v *= cos d`.

While held on a downslope, one trail particle each 0.04 s (life 0.35 s, so about 9 live).

Constants: `G = 620`, `GH = 1300`, `SG = 260`, `DIVE = 520`, `BRAKE = 400`, `DRAG = 0.05`,
`AIRDRAG = 0.02`, `VMIN = 200`, `VMAX = 680` (px and seconds). The level starts at 330 px/s.

Terrain: runs of 2,400 px. Each run has `n` cosine hills, `n` from {1, 2, 3, 4, 6} (hill length
2,400 to 400 px), with amplitude 150, 130, 100, 75, 45 px for those counts, times a per-run
factor from 0.75 to 1, times a growth factor from 0.55 (first run) to 1 (sixth run and later).
Each run starts and ends in a valley. The run is chosen by `hash2(run, 71)`, so the height is a
function of the position only. The first run of each visit has 3 small hills. Peak slopes are
0.2 (one long hill) to about 0.39.

Obstacles: a bomb floats about 70 px above the next crest, with a low line of sparks under it.
Holding (the dive) keeps the player on the ground and under it; a fast launch from that crest can
hit it. Before this change the bomb was on the ground and the player jumped over it with a tap.

Simulation of 90 s of the rule above (script in the session scratch directory, same constants
and terrain), distance in px:

- no press: 20,081, mean speed 223, no flight;
- press all the time: 25,354, mean 281;
- hold on downhill and when falling: 49,282, mean 547, 30 flights (13 PERFECT, 14 GOOD, 3 BAD);
- hold on uphill only: 19,482, mean 216.

## What we did not copy

- No day and night time limit, no islands, no Fever mode with doubled points. A count of
  perfect landings in a row multiplies the score of the next perfect landing only.
- No physics engine. The motion is a height function and the rule above.
- No speed coins; the treats and sparks of the level stay.

## Hero outline

The hero is a set of square cells (the `swarm`). The outline is one offscreen canvas for each hero
sprite (`haloOf`), made once: each cell drawn as a dark square (`#0b0d1e`, grown by 1.15 cells),
then a light square (`#fffaf0`, grown by 0.5 cells), then the cells themselves removed with
`destination-out` so that the gaps between cells show the background as before. Each frame draws
it with one `drawImage` at 0.62 alpha, with the swarm's centre, angle and scale, before the cells.
It applies to the hero in every level. It uses no `shadowBlur` (the GPU canvas path draws shadows
on the CPU, contract 9.12 of `docs/designissues/2026-12-03-gpu-compositor-layers.md`) and no
`getImageData`.

## Not checked

- The page on the iPhone and on the moto g06.
- `tools/ios/test_offline_page_draws.py` with a current engine: the library in the cloud checkout
  is from 2026-12-07 and gives 4 pass, 10 fail (out of 14) with the page before and after this
  change.
