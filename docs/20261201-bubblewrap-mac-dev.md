# BubbleWrap development builds on Apple Silicon

Plain `foafnaut` opens the installed native release. `foafnaut --bleeding-edge`
opens the verified local package at `~/.foafnaut/native-dev/current`. The
`--which` and `--version` options work on both selections, so a new dev build
can be checked before opening a window.

The native package job builds the Rust host with Cargo and builds the Cocoa
window library with Xcode's `xcrun clang`. Packaging checks the Mach-O load
commands of the host, renderer and window library. The check rejects the
`d3n0l4nd` section used by the former Deno standalone host.

The launcher passed all 28 launcher tests on Apple Silicon. The Mach-O
predicate rejected the installed legacy browser from `5ed35b39bd07` and passed
on the host, renderer and window library from the signed native `79361b6b828c`
release.
