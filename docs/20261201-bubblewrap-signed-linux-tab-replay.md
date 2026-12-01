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

The exact replay passed all assertions on fixture `1d48fc721` and workflow `2327a3986`.
It checked live titles and label pixels, both tab selection paths, active-tab close,
separate scroll positions and the translated link hit at frames 56, 58 and 59, separate
Back and Forward at frames 72 and 77, and last-tab close with native window disappearance
and exit status zero. The job verified the public tarball digest before and after replay.
[Exact job](https://github.com/danbri/factoidal-builds/actions/runs/46582469939/job/142420175398)
[Log artefact](https://github.com/danbri/factoidal-builds/actions/runs/46582469939/artifacts/15455453379)

For the same archive, the earlier direct-HTTPS replay showed frame 1 in 8,867.5 ms,
frame 2 in 20.1 ms and resized frame 3 in 87.9 ms. This replay first sampled frame 2,
which took 19.8 ms, then measured resized frame 3 at 89.9 ms. These are per-frame host
measurements. The blank-start replay recorded no frame. No fresh cold-launch timing is
claimed for frame 2.
