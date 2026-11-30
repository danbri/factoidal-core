# Signed Apple Silicon candidate acceptance

Use the core source commit recorded by the builds run. Verify the original
archive against its SHA-256 from the verified builds receipt before
extracting it. The installed runner takes the already extracted
`foafnaut-native-darwin-arm64` directory, so it does not copy the package.

The Rust probe executable needs to come from the exact candidate checkout.
A cached offline compile of the test executable is enough. In an isolated
checkout at the full expected SHA, run the following from
`labs/demos/foafnaut/native-desktop`. Use an existing native Cargo target
directory with room above the shared disk floor.

```sh
test "$(git rev-parse HEAD)" = "$CORE_SHA"
git diff --quiet HEAD
FOAFNAUT_HOST_COMMIT="$CORE_SHA" CARGO_PROFILE_TEST_DEBUG=0 \
  CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 CARGO_TARGET_DIR="$CARGO_CACHE" \
  cargo test --offline --locked --no-run
```

Cargo prints the absolute path of the Rust test executable. This command
does not build Lean, package a browser or run tests. Then run:

```sh
python3 labs/demos/foafnaut/native-desktop/verify-macos-installed-candidate.py \
  "$UNPACKED_PACKAGE" "$CORE_SHA" "$RUST_TEST_EXECUTABLE"
```

The script checks both source markers, the compiled host and probe stamps,
arm64 artefacts, strict macOS signatures and every manifest entry before
and after the run. The two packaged launchers must agree on the exact
renderer commit. It replays the signed host's headless render-plan and null
audio checks. All 21 required installed-engine tests must be present and
pass, including controls, forms, profile, cookies, HTTP/TLS and the binary
streamed download. Both streaming test variables point to the same
verified candidate library. The tests use serial execution and a disposable
home, temp, state and download directory. The browser's normal profile is
disabled for these probes. Their loopback sockets use controlled peers.

This is the headless stage. The exact Linux package has separate visible
Xvfb `--tabs` and `--controls` fixture runs with the isolated HTTPS replay
wrapper from the controls harness. The Mac HTTPS fixture needs the Quartz
replay and the shared desktop lease. Passing the installed probes alone
gives no measurements or evidence for a physical Mac gesture.

The harness was syntax-checked and the package verification function ran
against the earlier signed c3 Apple Silicon package without launching a
window or modifying the files. The exact d7 source lists all 21 probes.
A two-test libtest fixture confirmed that exact multi-test selection runs
each named test and skips an unrelated ignored test. Full acceptance awaits the signed package and its exact Rust test
executable.

## Live title candidate

For a candidate with live titles, dispatch the hosted installed
verification with both `native_macos_installed=true` and
`native_macos_live_title=true`. The second input requires
`packaged_engine_reports_live_title_for_its_own_tab` and records the
requirement in the receipt. The Settings command with page and address
focus is covered by the existing required Settings probe. The signed
b995 replay retains its original verifier and pinned wheel-assertion
overlay. An installed renderer probe does not open a window.
