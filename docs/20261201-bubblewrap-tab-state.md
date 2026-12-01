# Per-tab history and scroll in the 0.39.0 browser

The packaged-engine Rust test makes two BubbleWrap tabs with different history
entries and page links. Lean handles each tab selection from a press and
release. The test checks each restored scroll offset, the shifted link hit,
and each tab's Back destination after switching in both directions.

The Rust host test was built from the `v0.39.0` source plus the new test. It
passed against the extracted signed Apple Silicon 0.39.0 engine with both
source markers at `79361b6b828c`. It has no OS compositor, trackpad or
network inputs. The visible Linux replay remains open after a first Vulkan
presentation stall on a blank page.
[Published package](https://github.com/danbri/factoidal-builds/releases/tag/build-79361b6b828c-foafnaut-native-darwin-arm64)
· [Linux replay](https://github.com/danbri/factoidal-builds/actions/runs/46542837741)
