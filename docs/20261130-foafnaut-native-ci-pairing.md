# Foafnaut native desktop CI engine pairing

The core pull request workflow runs Rust formatting, lint and unit tests on
Linux and macOS. Both former runtime jobs launched the updated host against
the pinned 0.38.1 engine. The first runtime command failed at the font
operation with `unknown document operation`.
[Linux job](https://github.com/danbri/factoidal-core/actions/runs/46403844092/job/141796920344)
[macOS job](https://github.com/danbri/factoidal-core/actions/runs/46403844092/job/141796920716)

The desktop package checks local file URL escaping, Windows-1252 document
decoding and script execution against the packaged engine. The focused builds
workflow also checks click handling, session isolation and null-sink audio
against that engine. Keep the engine and host source commits in the archive
and use the same source commit for the integration gate.
[Desktop package workflow](https://github.com/danbri/factoidal-builds/pull/73)
[Desktop host policy cleanup](https://github.com/danbri/factoidal-core/issues/1269)
