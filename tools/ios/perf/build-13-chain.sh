#!/bin/bash
# Record of the chain that built, installed and ran phone build 13 on the shared Mac (2026-12-04:
# apply 3 s, precheck 8 s, Lean source 6 min 34 s, device build 3 min 20 s, app 6 s, install 16 s).
# It is kept in the repository because its place on the Mac (/private/tmp) is deleted by a
# restart. The routine that replaces it is tools/ios/phone.sh (not yet run on a Mac); until then a
# new phone build copies this file, changes SHA, BASE, the names with the build number and the
# runs, and runs it one step at a time or with `all`.
#
# Phone build 13: build 11 + build 12 (stage B settle raster, host fixes, thread CPU record) + the
# three repairs of issue 1395 (layout frame cost) + layers memory items 1, 7, 2 + the tick rate
# option (-BubblePopDisplayHz) + the frame time from the display link's target time
# (-BubblePopFrameTime) + the start line bubblepopStart.
# The cheap checks of the later steps (host files, page hash, Objective-C syntax with the define
# of the app build, cargo, the build script under /bin/bash) run in `precheck`, before the long
# Lean source step (skill foafnaut-ios, traps 12 and 16).
# No checkout and no merge: each file is written from the reviewed commit id with `git show`
# under /private/tmp. The device id is read at run time from an earlier local script and is never
# printed.
# Usage: build-13-chain.sh status | apply | precheck | source | build | install | runs | all | rest
#   all  = apply, precheck, source, build, install, runs; it stops at the first step that fails.
#   rest = build, install, runs, after a passed source step.
# The app is never deleted from the phone: install replaces it in place.
set -u
step=${1:-status}
out=/private/tmp/next-build
log=$out/b13.log
# The reviewed commit (073ae2d6c + the fix of the main thread id in BubblePopThreads.h).
SHA=af8dd79c89a322c6f3bc86e6fde53c353d016f9e
# The commit whose files the build tree holds before `apply` (phone build 11).
BASE=c7fda9255d2330c747a5a7a85cfa2136d5fe8997
WANT_PAGE=23309a0ca93e9d90e2056cfe6ecc62da8ade440fd392531ac595448fd8a41b65
# The project folder on the Mac (fetch only; no checkout there).
REPO=${BUBBLEPOP_REPO:-$HOME/working/factoidal-core}
LEANLOCK=${BUBBLEPOP_LEANLOCK:-$HOME/working/foafnaut-tools/leanlock.sh}
tree=/private/tmp/factoidal-ios-main-integration
lab=$tree/labs/demos/foafnaut
HT=$out/host-tree13
work=/private/tmp/bubblepop-ios-build/iphoneos
app=/private/tmp/ios-o2/derived/Build/Products/Release-iphoneos/BubblePopView.app
bundle=org.factoidal.foafnaut.ios-view-probe
# Host sources that the app build compiles or includes (every header that BubblePopView.m and
# Probe.m import at this commit).
HOST_SOURCES="BubblePopView.m BubblePopView.h BubblePopMemory.h BubblePopStart.h BubblePopTrace.h BubblePopThreads.h BubblePopDisplay.h BubblePopFrameTime.h BubblePopStartup.h Probe.m"

if [ "$step" = status ]; then
  date -u
  grep -a 'exit=\|rror\|DONE\|^== \|FAIL\|Locked\|STOPPED\|^apply \|LOCAL-CHANGE\|records=' "$log" 2>/dev/null | tail -n 40
  exit 0
fi

exec >>"$log" 2>&1
# Keep the Mac awake while this script runs (ends with the script).
/usr/bin/caffeinate -i -w $$ &

device_id() {
  dev=$(grep -m1 -o -- '--device [^ ]*' /private/tmp/bubblepop-ios-build/app-rec.sh | cut -d' ' -f2)
  [ -n "$dev" ] || { echo "no device id found"; return 1; }
}

do_apply() {
  echo "== apply $(date -u)"
  df -h /private/tmp | tail -1
  backup=$out/backup13; mkdir -p "$backup"
  written=0; same=0; replaced=0; failed=0
  while IFS=$'\t' read -r status path; do
    case "$path" in
      .claude*|*/.claude/*|*CLAUDE.md|*AGENTS.md|*.gitmodules|*.gitattributes|*.mcp.json) echo "SKIP $path"; continue;;
    esac
    if [ "$status" = D ]; then echo "DELETED-IN-COMMIT (left in tree) $path"; continue; fi
    mode=$(git -C "$REPO" ls-tree "$SHA" -- "$path" | cut -c1-6)
    case "$mode" in
      100644|100755) ;;
      *) echo "SKIP not a plain file (mode $mode) $path"; continue;;
    esac
    new=$(mktemp "$out/new-XXXXXX")
    if ! git -C "$REPO" show "$SHA:$path" > "$new"; then
      echo "FAIL show $path"; failed=$((failed + 1)); rm -f "$new"; continue
    fi
    dest="$tree/$path"
    if [ -f "$dest" ]; then
      if cmp -s "$new" "$dest"; then same=$((same + 1)); rm -f "$new"; continue; fi
      basehash=$(git -C "$REPO" rev-parse -q --verify "$BASE:$path" 2>/dev/null || echo none)
      desthash=$(git -C "$REPO" hash-object "$dest")
      if [ "$basehash" != "$desthash" ]; then
        lines=$(diff "$dest" "$new" | grep -c '^[<>]')
        mkdir -p "$backup/$(dirname "$path")"; cp -p "$dest" "$backup/$path"
        echo "LOCAL-CHANGE replaced, backup kept: $path ($lines lines differ from the new file)"
        replaced=$((replaced + 1))
      fi
    fi
    mkdir -p "$(dirname "$dest")"
    cat "$new" > "$dest"; rm -f "$new"
    [ "$mode" = 100755 ] && chmod +x "$dest"
    written=$((written + 1))
  done < <(git -C "$REPO" diff --no-renames --name-status "$BASE" "$SHA" -- formal/lean4 labs/demos/foafnaut tools)
  echo "apply written=$written same=$same local-replaced=$replaced failed=$failed"
  [ "$failed" -eq 0 ] && [ $((written + same)) -gt 0 ]
  rc=$?
  echo "apply exit=$rc $(date -u)"
  return $rc
}

do_precheck() {
  # Cheap checks of every later step, before the long Lean source step.
  echo "== precheck $(date -u)"
  src="$lab/build-web-render.sh"
  grep -q -F 'LAB_TESTS=${LAB_TESTS:-1}' "$src" || { echo "the build script has no LAB_TESTS switch"; echo "precheck exit=1"; return 1; }
  /bin/bash -n "$src"; rc=$?
  echo "bash syntax build-web-render.sh exit=$rc"; [ $rc -eq 0 ] || { echo "precheck exit=$rc"; return $rc; }
  /bin/bash -n "$tree/tools/ios/build-device.sh"; rc=$?
  echo "bash syntax build-device.sh exit=$rc"; [ $rc -eq 0 ] || { echo "precheck exit=$rc"; return $rc; }
  fp=$(python3 "$lab/formal-fingerprint.py" "$tree/formal/lean4/.lake/build/lib/lean"); rc=$?
  echo "formal fingerprint tool exit=$rc value=$(echo "$fp" | cut -c1-16)"; [ $rc -eq 0 ] || { echo "precheck exit=$rc"; return $rc; }
  # The host tree is written again from the commit on each precheck: a local edit in it is lost.
  rm -rf "$HT"; mkdir -p "$HT"
  for f in $HOST_SOURCES; do
    mkdir -p "$HT/tools/ios"
    git -C "$REPO" show "$SHA:tools/ios/$f" > "$HT/tools/ios/$f" || { echo "git show failed: tools/ios/$f"; echo "precheck exit=1"; return 1; }
  done
  for p in tools/ios/view-host/Cargo.toml tools/ios/view-host/Cargo.lock tools/ios/view-host/src/lib.rs \
      labs/demos/foafnaut/native-desktop/src/gpu.rs labs/demos/foafnaut/native-desktop/src/layers.rs \
      tools/ios/wd-listener/Cargo.toml tools/ios/wd-listener/Cargo.lock tools/ios/wd-listener/src/lib.rs \
      tools/ios/frame-record.py tools/ios/test_frame_record.py tools/ios/perf/phone-records.py \
      tools/ios/pages/foafnaut-ident-sound-noconv.html; do
    mkdir -p "$HT/$(dirname "$p")"
    git -C "$REPO" show "$SHA:$p" > "$HT/$p" || { echo "git show failed: $p"; echo "precheck exit=1"; return 1; }
  done
  # Every header that the two host files import must be in the host tree.
  for f in BubblePopView.m Probe.m; do
    for h in $(grep -o '^#import "[^"]*"' "$HT/tools/ios/$f" | cut -d'"' -f2); do
      [ -f "$HT/tools/ios/$h" ] || { echo "header not in the host list: $h (imported by $f)"; echo "precheck exit=1"; return 1; }
    done
  done
  echo "host headers: all imports are in the host tree"
  got=$(shasum -a 256 "$HT/tools/ios/pages/foafnaut-ident-sound-noconv.html" | cut -d' ' -f1)
  echo "page sha256 $got"
  [ "$got" = "$WANT_PAGE" ] || { echo "page hash is not the reviewed one"; echo "precheck exit=1"; return 1; }
  SDK=$(xcrun --sdk iphoneos --show-sdk-path)
  for f in BubblePopView.m Probe.m; do
    # -DBUBBLEPOP_VIEW_PROBE: the define of the app build (signing/BubblePopView.xcconfig).
    xcrun --sdk iphoneos clang -fsyntax-only -fobjc-arc -Wall -Wextra -target arm64-apple-ios18.0 \
      -DBUBBLEPOP_VIEW_PROBE -isysroot "$SDK" -I "$HT/tools/ios" "$HT/tools/ios/$f"
    rc=$?; echo "objc syntax $f exit=$rc"; [ $rc -eq 0 ] || { echo "precheck exit=$rc"; return $rc; }
  done
  /usr/bin/python3 "$HT/tools/ios/test_frame_record.py" 2>&1 | tail -1
  export CARGO_TARGET_DIR=/private/tmp/bubblepopview-cargo-target
  cargo build --release --locked --target aarch64-apple-ios \
    --manifest-path "$HT/tools/ios/view-host/Cargo.toml" > "$out/b13-cargo.log" 2>&1
  rc=$?; echo "cargo exit=$rc $(date -u)"; tail -3 "$out/b13-cargo.log"
  echo "precheck exit=$rc $(date -u)"
  return $rc
}

do_source() {
  # Lean source build of the engine in the phone build tree, with LAB_TESTS=0 (a device build:
  # the tests of these changes ran in the cloud on the same commit) and the skip rule.
  echo "== source $(date -u)"
  src="$lab/build-web-render.sh"
  rmdir "$lab/.build/web-render/lock" 2>/dev/null && echo "removed a stale lock directory"
  : > "$out/b13-source-start"
  export PATH="$HOME/.elan/bin:$PATH"; export LAB_SKIP=1; export LAB_TESTS=0
  "$LEANLOCK" "$tree/formal/lean4" /bin/bash "$src" --source-only > "$out/b13-lean-source.log" 2>&1
  rc=$?
  tail -4 "$out/b13-lean-source.log"
  grep -a -c '^LEAN \|Built \|Compiling ' "$out/b13-lean-source.log" | sed 's/^/lean progress lines: /'
  grep -a 'LAB_SKIP:\|LAB_TESTS=0' "$out/b13-lean-source.log" | head -6
  ls -la "$lab/.build/web-render/native-extra-c-files.txt" 2>&1
  find "$lab/.build/web-render/ir" -name '*.c' -newer "$out/b13-source-start" | wc -l | sed 's/^/new lab C files: /'
  if [ $rc -eq 0 ] && ! grep -a -q 'WEB_RENDER_SOURCE_RC=0' "$out/b13-lean-source.log"; then
    echo "the source build did not print WEB_RENDER_SOURCE_RC=0"; rc=1
  fi
  echo "source exit=$rc $(date -u)"
  return $rc
}

do_build() {
  echo "== build $(date -u)"
  [ -f "$HT/tools/ios/BubblePopView.m" ] || { echo "no host tree: run precheck first"; echo "build exit=1"; return 1; }
  export CARGO_TARGET_DIR=/private/tmp/bubblepopview-cargo-target
  export BUBBLEPOP_WORK="$work"
  export BUBBLEPOP_LEAN_SRC=/private/tmp/foafnaut-ios-lean-src/src
  export BUBBLEPOP_MIMALLOC_SRC=/private/tmp/foafnaut-ios-mimalloc
  export BUBBLEPOP_LIBUV_SRC=/private/tmp/foafnaut-ios-libuv
  export BUBBLEPOP_LEAN_PREFIX=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1
  export PATH="$HOME/.elan/bin:$PATH"
  /bin/bash "$tree/tools/ios/build-device.sh" --sdk iphoneos --jobs 6 runtime engine > "$out/b13-device-build.log" 2>&1
  rc=$?
  echo "device build exit=$rc $(date -u)"
  grep -E '^# step|to compile|^archive|fast path|rror' "$out/b13-device-build.log" | head -20
  [ $rc -eq 0 ] || return $rc
  # The Xcode project and its source folder (set up for issue 1337; signing is local to the Mac).
  bt=/tmp/factoidal-1337-device-setup/tools/ios
  mkdir -p "$out/backup-host-b13"
  for f in $HOST_SOURCES; do
    [ -f "$bt/$f" ] && cp -p "$bt/$f" "$out/backup-host-b13/$f"
    cp "$HT/tools/ios/$f" "$bt/$f" || { echo "copy to the app source folder failed: $f"; echo "build exit=1"; return 1; }
  done
  inputs=/private/tmp/bubblepopview-next
  rm -rf "$inputs"; mkdir -p "$inputs"
  cp "$HT/tools/ios/pages/foafnaut-ident-sound-noconv.html" "$inputs/FirstPage.html" || return 1
  cp -c "$CARGO_TARGET_DIR/aarch64-apple-ios/release/libbubblepop_ios_view_host.a" "$inputs/libview_host.a" || return 1
  for f in liblean_core.a liblean_time.a libleanrt.a libuv.a libweb_render.a; do
    cp -c "$work/lib/$f" "$inputs/$f" || return 1
  done
  ls -la "$inputs"
  proj=/tmp/factoidal-1337-device-setup/tools/ios/signing/BubblePopView.xcodeproj
  xcodebuild -project $proj -scheme BubblePopView -configuration Release \
    -destination 'generic/platform=iOS' -derivedDataPath /private/tmp/ios-o2/derived -allowProvisioningUpdates \
    BUBBLEPOP_INPUTS="$inputs" build > "$out/b13-xcodebuild.log" 2>&1
  rc=$?
  echo "xcodebuild exit=$rc $(date -u)"
  grep -E "error:|Undefined|duplicate symbol|BUILD (SUCCEEDED|FAILED)" "$out/b13-xcodebuild.log" | head -30
  [ $rc -eq 0 ] || return $rc
  echo "bundle page sha256 $(shasum -a 256 "$app/FirstPage.html" | cut -d' ' -f1)"
  rm -rf "$out/app-b13"; mkdir -p "$out/app-b13"
  cp -Rc "$app" "$out/app-b13/" && echo "copy kept: $out/app-b13"
  echo "B13_BUILD_DONE"
  echo "build exit=0 $(date -u)"
  return 0
}

do_install() {
  echo "== install $(date -u)"
  grep -a -q B13_BUILD_DONE "$log" || { echo "build 13 is not built"; echo "install exit=1"; return 1; }
  device_id || return 1
  xcrun devicectl device install app --device "$dev" "$app" > "$out/b13-install.log" 2>&1
  rc=$?
  sed -E "s/$dev/<id>/g" "$out/b13-install.log" | tail -4
  echo "install exit=$rc $(date -u)"
  return $rc
}

run() {  # run NAME SECONDS [launch arguments...]
  name=$1; seconds=$2; shift 2
  timeout "$seconds" xcrun devicectl device process launch --console --terminate-existing \
    --device "$dev" "$bundle" -- "$@" > "$out/console-$name.txt" 2>&1
  echo "console $name exit=$? $(date -u) records=$(grep -a -c bubblepopFrames "$out/console-$name.txt")"
  grep -a -E "rror|Locked|denied|bubblepopRenderScale|bubblepopAudio|bubblepopPage|bubblepopAnimationScale|bubblepopFrameLatency|bubblepopSnapshot|bubblepopDisplayHz|bubblepopFrameTime|bubblepopStart|bubblepopThreadCpu" \
    "$out/console-$name.txt" | sed -E "s/$dev/<id>/g" | head -10 | cut -c1-260
}

pull() {  # pull NAME: Documents/window.png of the last run to window-NAME.png
  xcrun devicectl device copy from --device "$dev" --domain-type appDataContainer \
    --domain-identifier "$bundle" --source Documents/window.png \
    --destination "$out/window-$1.png" > "$out/pull-window-$1.log" 2>&1
  echo "pull $1 exit=$? $(ls -la "$out/window-$1.png" 2>/dev/null | awk '{print $5, $6, $7, $8}')"
}

do_runs() {
  # The runs of tools/ios/perf/build-13-runs.txt.
  echo "== runs $(date -u)"
  device_id || return 1
  xcrun devicectl device info lockState --device "$dev" 2>&1 | grep -i -E 'lock|passcode|error|unavailable|connected' | sed -E "s/$dev/<id>/g" | head -8
  # 1. The default launch (layers on, 60 ticks, frame time from the target time) with the memory
  #    owners and the CPU by thread group in each one-second record.
  run b13-default 60 -BubblePopMemoryOwners 1 -BubblePopThreadCpu 1
  if [ "$(grep -a -c bubblepopFrames "$out/console-b13-default.txt")" -eq 0 ]; then
    echo "runs STOPPED: the first run gave no frame record (phone locked, or the app did not start)"
    echo "runs exit=1 $(date -u)"
    return 1
  fi
  # 2. The plain path with the same records: the comparison for run 1 in the same build.
  run b13-plain 60 -BubblePopLayers 0 -BubblePopMemoryOwners 1 -BubblePopThreadCpu 1
  # 3 and 4. The tick rate: 90 and 120 ticks for each second, with the CPU by thread group.
  run b13-hz90 60 -BubblePopDisplayHz 90 -BubblePopThreadCpu 1
  run b13-hz120 60 -BubblePopDisplayHz 120 -BubblePopThreadCpu 1
  # 5. The frame time from the callback (the rule of build 11), for the step comparison.
  run b13-callback 30 -BubblePopFrameTime callback
  # 6 and 7. The window picture at 3 s, with layers and with the plain path.
  run b13-window-layers 10 -BubblePopLayers 1
  pull b13-layers
  run b13-window-plain 10 -BubblePopLayers 0
  pull b13-plain
  echo "B13_RUNS_DONE"
  echo "runs exit=0 $(date -u)"
  return 0
}

case "$step" in
  apply) do_apply ;;
  precheck) do_precheck ;;
  source) do_source ;;
  build) do_build ;;
  install) do_install ;;
  runs) do_runs ;;
  all)
    echo "== all start $(date -u) commit $SHA"
    for s in apply precheck source build install runs; do
      "do_$s" || { echo "B13 ALL STOPPED at $s $(date -u)"; exit 1; }
    done
    echo "B13_ALL_DONE $(date -u)"
    ;;
  rest)
    echo "== rest start $(date -u) commit $SHA (after a passed source step)"
    grep -a -q '^source exit=0' "$log" || { echo "B13 REST STOPPED: no passed source step in the log"; exit 1; }
    for s in build install runs; do
      "do_$s" || { echo "B13 ALL STOPPED at $s $(date -u)"; exit 1; }
    done
    echo "B13_ALL_DONE $(date -u)"
    ;;
  *) echo "unknown step: $step"; exit 2 ;;
esac
