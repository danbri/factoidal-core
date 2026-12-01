# Visible tab controls on the signed Foafnaut Linux release

The tab replay reuses the Foafnaut 0.39.0 archive for Core `79361b6b828c`. Its SHA-256 is
`c686364b84c8671a45bb60a02b6bdb23875989da1626cb835e9bc2a5291b8af5`.
The sealed X11 fixture runs on the existing executable and renderer without Deno.

The first exact replay passed new tabs, live title changes, both selection paths and
active-tab close. It then read an earlier X11 capture for one scrolled link. The corrected
fixture `cbfafbb93` checks both the host scroll receipt and the link ink at the exact
offset before continuing. Its successor's blank startup stalled before presenting.
This replay starts with the known HTTPS fixture, disables profile storage for tab tests,
and requires both the first receipt and a real resized capture in the same warmed window.
It reports both frame durations and keeps the full later scroll, link, history and
last-window assertions. [First replay](https://github.com/danbri/factoidal-builds/actions/runs/46541896735)
[Blank replay](https://github.com/danbri/factoidal-builds/actions/runs/46542837741)
