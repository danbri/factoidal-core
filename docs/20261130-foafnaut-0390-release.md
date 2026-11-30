# Foafnaut 0.39.0 release note

Source cut on 30 November 2026. Publication is pending. Foafnaut is scheduled first, followed by @factoidal/core on npm and Textnaut from the same marked core engine commit.

BubbleWrap is an optional native desktop host for Apple Silicon and Linux x86-64. Lean decides navigation and page behaviour and prepares the frames. Rust presents those frames and handles windows, input and I/O. [Native host issue](https://github.com/danbri/factoidal-core/issues/1233)

- The 9254 development preview passed 23 installed Apple Silicon probes, including live tab titles, and its package manifest covered 76 files. [Apple Silicon evidence](https://github.com/danbri/factoidal-builds/actions/runs/46522152314/artifacts/15427253523)
- Visible Linux tests on the same source exercised live tab titles, address entry and clipboard, Back and Forward, a fresh Reload, Find, Settings, Console and downloads. [Titles](https://github.com/danbri/factoidal-builds/actions/runs/46515748776) · [History and clipboard](https://github.com/danbri/factoidal-builds/actions/runs/46515748946) · [Controls](https://github.com/danbri/factoidal-builds/actions/runs/46515748948)
- The full Lean corpus and the Linux and Hub build passed on 9254. The paired Linux and Apple Silicon WPT comparison of that preview against 0.38.1 is in progress. The final 0.39.0 build receipts and WPT results are pending. [Lean corpus](https://github.com/danbri/factoidal-core/actions/runs/46513217195) · [Linux and Hub](https://github.com/danbri/factoidal-builds/actions/runs/46508270425) · [Paired WPT](https://github.com/danbri/factoidal-builds/actions/runs/46522163767)

Claims: 13 in foundation/claims.toml (0 reviewed by the owner). `python3 -I tools/claims-gate.py` exit 0.
Defects found by proof since the last release: 0 (label found-by-proof in danbri/factoidal-core and danbri/factoidal).
