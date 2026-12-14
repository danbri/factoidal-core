#!/usr/bin/env bash
# Build only the HTML/DOM/style/layout/common-scene and SVG rendering closure.
set -euo pipefail
LAB=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$LAB/../../.." && pwd)
PROJECT="$ROOT/formal/lean4"
BUILD="$LAB/.build/web-render"
MODE=${1:---native}
case "$MODE" in --native|--wasm|--source-only) ;; *) echo 'usage: build-web-render.sh [--native|--wasm|--source-only]' >&2; exit 2;; esac
AVAILABLE=$(df -Pk "$ROOT" | awk 'NR==2 {print $4}')
if [ "$AVAILABLE" -lt 3145728 ]; then echo 'Need at least 3 GiB free before building' >&2; exit 1; fi
mkdir -p "$BUILD/olean" "$BUILD/ir" "$BUILD/obj-native" "$BUILD/obj-wasm" "$BUILD/engines"
if ! mkdir "$BUILD/lock"; then echo 'Web renderer build already running' >&2; exit 1; fi
trap 'rmdir "$BUILD/lock"' EXIT
# Optional receipt for the formal Lake targets of a completed native or source build.
# Resolve the caller's path before entering the Lake project, and invalidate an old receipt.
LAKE_TARGETS_FILE=${FOAFNAUT_LAKE_TARGETS_FILE:-}
LAKE_TARGETS=()
warn_lake_targets(){
  printf 'WARNING: optional Lake targets receipt %s (%s)\n' "$1" "$LAKE_TARGETS_FILE" >&2
}
if [ -n "$LAKE_TARGETS_FILE" ]; then
  case "$LAKE_TARGETS_FILE" in /*) ;; *) LAKE_TARGETS_FILE="$PWD/$LAKE_TARGETS_FILE";; esac
  if ! rm -f -- "$LAKE_TARGETS_FILE"; then
    warn_lake_targets 'could not clear the previous path; receipt disabled for this build'
    LAKE_TARGETS_FILE=
  elif [ ! -d "$(dirname "$LAKE_TARGETS_FILE")" ]; then
    warn_lake_targets 'has no parent directory; receipt disabled for this build'
    LAKE_TARGETS_FILE=
  elif [ "$MODE" = --wasm ]; then
    warn_lake_targets 'supports --native and --source-only; receipt disabled for this build'
    LAKE_TARGETS_FILE=
  fi
fi
# Record the arguments of each successful call without maintaining a second target list.
lake_build(){
  lake build "$@" || return $?
  if [ -n "$LAKE_TARGETS_FILE" ]; then LAKE_TARGETS+=("$@"); fi
}
publish_lake_targets(){
  [ -n "$LAKE_TARGETS_FILE" ] || return 0
  local lean_version leanc_version= cc_version= hacl_cc_version=
  if ! lean_version=$(lean --version) || [ -z "$lean_version" ]; then
    warn_lake_targets 'could not query the Lean version; receipt skipped'
    return 0
  fi
  if [ "$MODE" = --native ] && {
    ! leanc_version=$(leanc --version) || [ -z "$leanc_version" ] ||
    ! cc_version=$("${CC:-cc}" --version) || [ -z "$cc_version" ] ||
    ! hacl_cc_version=$("$HACL_CC" --version) || [ -z "$hacl_cc_version" ]
  }; then
    warn_lake_targets 'could not query the native C compiler versions; receipt skipped'
    return 0
  fi
  if ! python3 - "$LAKE_TARGETS_FILE" "$MODE" "$ENGINE_COMMIT" "$ENGINE_BUILD" "$LAB_TESTS" "$lean_version" \
    "$leanc_version" "$cc_version" "$hacl_cc_version" "${LAKE_TARGETS[@]}" <<'PY'
import hashlib
import json
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

path, mode, commit, build_record, lab_tests, lean, leanc, cc, hacl_cc, *targets = sys.argv[1:]
path = Path(path)
build_record = Path(build_record)

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

receipt = {
    'format': 'foafnaut-lake-targets-v1',
    'mode': mode,
    'coreSha': commit,
    'leanToolchain': Path('lean-toolchain').read_text().strip(),
    'leanVersion': lean,
    'compilers': {'leanc': leanc, 'cc': cc, 'haclCc': hacl_cc} if mode == '--native' else None,
    'labTests': lab_tests == '1',
    'buildRecordSha256': digest(build_record),
    'sourceWitnessSha256': (
        digest(build_record.with_name('source-witness.json')) if mode == '--native' else None
    ),
    'targets': targets,
}
with TemporaryDirectory(prefix='.lake-targets-', dir=path.parent) as temp:
    pending = Path(temp) / path.name
    pending.write_text(json.dumps(receipt, indent=2) + '\n')
    pending.replace(path)
PY
  then
    warn_lake_targets 'could not publish; receipt skipped'
    if ! rm -f -- "$LAKE_TARGETS_FILE"; then
      warn_lake_targets 'could not clear the failed path'
    fi
  fi
}
# Lake always runs from this explicit project directory; no second Lean package.
cd "$PROJECT"
export LEAN_NUM_THREADS=2
export EMCC_CORES=2
export BINARYEN_CORES=2
# C compiles of the generated Lean IR and HACL* are independent, so they run COMPILE_JOBS
# at a time (default: the core count, at most 4; COMPILE_JOBS=1 is the old serial order).
# Objects are linked in the same order as before, whatever order they finish in.
# FOAFNAUT_CC_LAUNCHER (for example ccache) goes in front of the native C compiler; for
# Wasm, Emscripten's own EM_COMPILER_WRAPPER does the same.
CPUS=$(getconf _NPROCESSORS_ONLN 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 1)
COMPILE_JOBS=${COMPILE_JOBS:-$(( CPUS < 4 ? CPUS : 4 ))}
LAUNCH=()
[ -n "${FOAFNAUT_CC_LAUNCHER:-}" ] && LAUNCH=("$FOAFNAUT_CC_LAUNCHER")
# LAB_CCACHE=1 (off by default; https://github.com/danbri/factoidal-core/issues/1390): ccache in
# front of the native C compiles, keyed by content, shared by all worktrees of one user.
# CCACHE_BASEDIR=$ROOT makes the absolute paths of each worktree relative to formal/lean4, the
# working directory of every compile; without it a second worktree gets 0 hits (trial of
# 2026-12-03, docs/designissues/2026-12-03-lean-build-caching.md section 6). Wasm compiles are
# not changed (EM_COMPILER_WRAPPER is for those).
LAB_CCACHE=${LAB_CCACHE:-0}
if [ "$LAB_CCACHE" = 1 ]; then
  command -v ccache >/dev/null || { echo 'LAB_CCACHE=1 but ccache is not on PATH (apt-get install ccache, or brew install ccache); build refused' >&2; exit 1; }
  [ -z "${FOAFNAUT_CC_LAUNCHER:-}" ] || { echo 'LAB_CCACHE=1 and FOAFNAUT_CC_LAUNCHER are both set: set one; build refused' >&2; exit 1; }
  LAUNCH=(ccache)
  export CCACHE_BASEDIR="$ROOT"
  # This run's results only: the cache's own counters add up all builds that share it.
  export CCACHE_STATSLOG="$BUILD/ccache-stats.log"
  : > "$CCACHE_STATSLOG"
fi
# LAB_TESTS=0 skips the test steps: the Lean test files after the lab modules (each a `lean -R`
# run whose #guard lines the interpreter evaluates) and SVGRasterChecks, the native test program
# of the CPU raster (https://github.com/danbri/factoidal-core/issues/1390). The engine is built
# and checked as before (hygiene ratchet, budgets, symbol checks). Default 1: every test runs.
# For a device build that a full build of the same commit has tested; it replaces the text filter
# that removed the test lines from a copy of this script.
LAB_TESTS=${LAB_TESTS:-1}
case "$LAB_TESTS" in 0|1) ;; *) echo "LAB_TESTS must be 0 or 1, not '$LAB_TESTS'; build refused" >&2; exit 2;; esac
COMPILE_PIDS=()
COMPILE_FAILED=0
# Every compile command, one per line, shell-quoted: CI recompiles a sample without its cache
# and compares the objects (factoidal-builds scripts/cache-audit.sh).
COMPILE_LOG="$BUILD/compile-commands.txt"
: > "$COMPILE_LOG"
# compile_bg COMMAND...: start one compile, after waiting for the oldest when COMPILE_JOBS run.
compile_bg(){
  printf '%q ' "$@" >> "$COMPILE_LOG"; printf '\n' >> "$COMPILE_LOG"
  if [ "${#COMPILE_PIDS[@]}" -ge "$COMPILE_JOBS" ]; then
    wait "${COMPILE_PIDS[0]}" || COMPILE_FAILED=1
    COMPILE_PIDS=(${COMPILE_PIDS[@]+"${COMPILE_PIDS[@]:1}"})
  fi
  "$@" &
  COMPILE_PIDS+=($!)
}
# compile_wait: wait for every started compile; any failure stops the build.
compile_wait(){
  local pid
  for pid in ${COMPILE_PIDS[@]+"${COMPILE_PIDS[@]}"}; do wait "$pid" || COMPILE_FAILED=1; done
  COMPILE_PIDS=()
  [ "$COMPILE_FAILED" = 0 ] || { echo 'A C compile failed (its error is above); build refused' >&2; exit 1; }
}
if [ "$MODE" = --wasm ]; then
export EM_CACHE="$BUILD/emscripten-cache"
if [ ! -s "$EM_CACHE/sysroot_install.stamp" ]; then
  TOOL_CACHE=$(python3 - "$(command -v emcc)" <<'PY'
from pathlib import Path
import sys
emcc=Path(sys.argv[1]).resolve().parent
# Beside emcc in an emsdk install; ../libexec/cache in a Homebrew one.
print(next((c for c in (emcc/"cache",emcc.parent/"libexec"/"cache") if c.is_dir()),emcc/"cache"))
PY
)
  mkdir -p "$EM_CACHE"
  cp -R "$TOOL_CACHE/." "$EM_CACHE/"
fi
fi
# BubblePopJS's realm as data: the prelude runs once here, and LeanJSRealmData.lean (not in
# git) holds the heap it leaves, which the first page decodes (WasmVM/Hosts/LeanJSRealm.lean).
# LeanJS's include_str inputs (prelude.js, webassembly.js) are Lake input_files its library
# needs (lakefile.lean), so a newer prelude rebuilds LeanJS, and the realm, in this lake build.
PRELUDE="$ROOT/tools/wasmvm/quickjs/prelude.js"
lake_build bubblepop-realm
# BubblePopJS is the default on the Hub too, so the Wasm build carries the realm as data
# (+598 KB, +140 KB gzipped, 2026-11-09 figures): the first page does not lex and run prelude.js.
REALM_SOURCE="$PRELUDE"
.lake/build/bin/bubblepop-realm L4Factoidal/WasmVM/Hosts/LeanJSRealmData.lean "$REALM_SOURCE"
CORE=(L4Factoidal.Epub L4Factoidal.Codec.Icc L4Factoidal.Par.Chunked L4Factoidal.Codec.Inflate L4Factoidal.Codec.VP8Alpha L4Factoidal.WHATWG.URL.PercentDecode L4Factoidal.DOM.OfXml L4Factoidal.Rendering.Layout L4Factoidal.Rendering.SfntProfile L4Factoidal.Rendering.Links L4Factoidal.Rendering.Layers L4Factoidal.XML.NamespaceView L4Factoidal.Tdb2.Format L4Factoidal.Rendering.FloatFormat L4Factoidal.Syntax.IriResolve L4Factoidal.Rendering.RdfView L4Factoidal.Rendering.FontRequests L4Factoidal.Unicode.BidiData L4Factoidal.Unicode.Bidi L4Factoidal.XSLT.Transform L4Factoidal.XSLT4.Transform L4Factoidal.UI.PolicyProtocol L4Factoidal.UI.Presentation L4Factoidal.UI.Geometry L4Factoidal.UI.LayoutPolicy L4Factoidal.Syntax.Turtle L4Factoidal.JSON.Parser L4Factoidal.JSON.Serialize L4Factoidal.WasmVM.Api L4Factoidal.WasmVM.Bench.Engine L4Factoidal.WasmVM.Tests.Proposals L4Factoidal.WasmVM.Wasi L4Factoidal.WasmVM.Hosts.Page L4Factoidal.WasmVM.Hosts.PageAot L4Factoidal.WHATWG.Encoding.Sniff L4Factoidal.WHATWG.Encoding.Resource L4Factoidal.WasmVM.Hosts.LeanJS L4Factoidal.WasmVM.Hosts.LeanJSRealm L4Factoidal.WasmVM.Hosts.LeanJSWorkers L4Factoidal.EventLoop.Model L4Factoidal.EventLoop.Dispatch L4Factoidal.SPARQL.Query L4Factoidal.SPARQL.Parser L4Factoidal.SPARQL.StorePlan L4Factoidal.Planner.Kinds.Memory L4Factoidal.Planner.FromQuery L4Factoidal.RDF.Pretty L4Factoidal.FrameCost.Band L4Factoidal.FrameCost.Lru L4Factoidal.Rendering.ComputedValues L4Factoidal.Rendering.FontFaceRule L4Factoidal.Rendering.Smil L4Factoidal.Rendering.ClipTheorems L4Factoidal.Rendering.InkBound L4Factoidal.HTML.CspSource L4Factoidal.Net.Subresource L4Factoidal.Net.Navigation L4Factoidal.Net.NativeHttpCookies L4Factoidal.Net.NavigationTheorems L4Factoidal.Net.TorSetting L4Factoidal.Net.TlsSetting L4Factoidal.Rendering.GridResolved L4Factoidal.Rendering.ImportTree L4Factoidal.Rendering.InitialImagePhase L4Factoidal.HostContract.Trace L4Factoidal.HTML.AccessibleTree L4Factoidal.WebAudio.RenderSide L4Factoidal.WebAudio.Sink L4Factoidal.WebAudio.Sound L4Factoidal.WebAudio.Decode L4Factoidal.LWS.Client.Machine L4Factoidal.Risk L4Factoidal.PageCanvas.Gpu L4Factoidal.WebDriver.Carry L4Factoidal.WebDriver.Cookies L4Factoidal.WebDriver.Prompts)
lake_build "${CORE[@]}" L4Factoidal.Rendering.Tests L4Factoidal.Rendering.CascadeTests L4Factoidal.Rendering.TableLayoutTests L4Factoidal.Rendering.FlexLayoutTests L4Factoidal.Rendering.PositionLayoutTests L4Factoidal.Rendering.GridLayoutTests L4Factoidal.Rendering.ReplacedTests L4Factoidal.Rendering.RdfViewTests L4Factoidal.Rendering.FontLayoutTests L4Factoidal.Rendering.FontFaceTests L4Factoidal.Rendering.FontProviderTests L4Factoidal.Rendering.FontDataTests L4Factoidal.Rendering.FontFaceRuleTests L4Factoidal.Rendering.SfntMarkTheorems L4Factoidal.Rendering.SmilTests L4Factoidal.Rendering.InkBoundTests L4Factoidal.WasmVM.Tests.LeanJSRealm L4Factoidal.WasmVM.Tests.LeanJSWorkers L4Factoidal.DOM.XPath.Theorems L4Factoidal.FrameCost.Cull
export LEAN_PATH="$BUILD/olean:$PROJECT/.lake/build/lib/lean"
# The HTTP codec of the native library, built here, before the lab modules: a module that Lake
# builds or restores from its cache after the lab pass gets a .trace newer than every lab .olean, and
# the next LAB_SKIP=1 run then compiled every lab module again (2026-12-03, these two modules,
# restored from the shared cache at the end of a lab pass; issue 1390).
NATIVE_HTTP_MODULES=(L4Factoidal.HTTP.ClientH1 L4Factoidal.HTTP.ClientH1Wire L4Factoidal.HTTP.H2.HuffmanTable L4Factoidal.HTTP.H2.Huffman L4Factoidal.HTTP.H2.HPACK L4Factoidal.HTTP.H2.Frame L4Factoidal.HTTP.H2.Client L4Factoidal.HTTP.ClientH2Wire)
if [ "$MODE" = --native ] || [ "$MODE" = --source-only ]; then lake_build "${NATIVE_HTTP_MODULES[@]}"; fi
LAB_MODULES=(Graphics GraphicsPrepared Font SVGPathData SVGCurves SVGPath SVGReferences SVGCSS SVGDash SVGDashUnits SVGStroke ImagePNG ImageJPEG ImageGIF ImageBMP ImageData SVG SVGAnimate SVGRaster SVGText SVGScript SVGForgiving SVGCssColour WebRenderSVG WebRender WebHit WebRenderRDF WebRenderFont WebRenderFontRequests WebBundledFontCatalogue WebBundledFonts WebSystemFonts WebRuntimeSettings WebRenderScript WebSelection WebHistory WebRoute WebGesture WebShell WebGlyphWarp WebPrint Geometry SceneSVG FoafGraph FoafNaut WebGraph WebXslt WebWasmSample WebWasm WebEventLoop WebScripts WebAudioRun WebFeeds WebState WebPod WebSparql WebRepaint WebAccept WebConsole WebPaint WebLayerCount WebLayers WebBuild WebAbout WebHostContract WebDocument WebSession RenderPlan)
# The engine's own build facts (WebBuild.lean reads this file with include_str when it
# compiles): the release number of npm/factoidal/package.json, the full commit, the build
# time, uncommitted changes, and whether the commit is the tagged release.
ENGINE_VERSION=$(sed -n 's/^  "version": "\([^"]*\)".*/\1/p' "$ROOT/npm/factoidal/package.json" | head -1)
ENGINE_COMMIT=$(git -C "$ROOT" rev-parse HEAD 2>/dev/null || true)
ENGINE_DIRTY=false
[ -n "$(git -C "$ROOT" status --porcelain --untracked-files=no 2>/dev/null)" ] && ENGINE_DIRTY=true
ENGINE_RELEASE=false
if [ "$ENGINE_DIRTY" = false ] && [ -n "$ENGINE_VERSION" ] && git -C "$ROOT" tag --points-at HEAD 2>/dev/null | grep -qx "v$ENGINE_VERSION"; then ENGINE_RELEASE=true; fi
ENGINE_IDENTITY=$(printf 'version=%s\ncommit=%s\nbuiltAt=%s\ndirty=%s\nrelease=%s\n' "$ENGINE_VERSION" "$ENGINE_COMMIT" "$(date -u +%Y-%m-%dT%H:%M:%SZ)" "$ENGINE_DIRTY" "$ENGINE_RELEASE")
ENGINE_BUILD="$BUILD/engine-build.txt"
HYGIENE_JSON="$BUILD/hygiene.json"
format_hygiene_counts(){
  python3 - "$1" <<'PY'
import json
import sys

try:
    with open(sys.argv[1]) as source:
        counts = json.load(source)
    for part, key in (("lab", "hygieneLab"), ("formal", "hygieneFormal")):
        c = counts[part]
        fields = ("modules", "unsafe", "implemented_by", "partial_def", "extern", "opaque")
        if any(type(c[field]) is not int or c[field] < 0 for field in fields):
            raise ValueError(f"{part} counts must be non-negative integers")
        print(f"{key}={c['modules']} modules: {c['unsafe']} unsafe, {c['implemented_by']} implemented_by, {c['partial_def']} partial def, {c['extern']} extern, {c['opaque']} opaque")
except (OSError, KeyError, TypeError, ValueError) as error:
    sys.exit(f"{sys.argv[1]}: {error}")
PY
}
write_engine_build(){
  printf '%s\n' "$ENGINE_IDENTITY"
  if [ -n "$1" ]; then printf '%s\n' "$1"; fi
}
# LabHygiene imports WebBuild. Use previous counts for the first compile if available;
# only the freshly checked counts below can confirm those bytes for this build.
PREVIOUS_COUNTS=$(format_hygiene_counts "$HYGIENE_JSON" 2>/dev/null) || PREVIOUS_COUNTS=
rm -f "$HYGIENE_JSON"
write_engine_build "$PREVIOUS_COUNTS" > "$ENGINE_BUILD"
# Skip rule, only with LAB_SKIP=1 (https://github.com/danbri/factoidal-core/issues/1390). Without
# it, each build compiles every lab module (SVGRaster alone: 6 to 12 minutes) and every C file,
# also when one late module changed: on 2026-12-03 a one-module fix of the GPU layers cost 55
# minutes in the cloud and 14 on the Mac. With LAB_SKIP=1 a module is not compiled again when all
# of these hold (file times, as `make` does):
#   - no module before it in LAB_MODULES was compiled in this run (the list is in import order);
#   - its .olean and .c are newer than its source and than each file it names with include_str or
#     include_bytes (a module with such a call that this rule cannot read is always compiled);
#   - its .olean is not older than the .olean of a module before it (a build that stopped after
#     it compiled an earlier module leaves the later ones stale);
#   - no .olean of formal/lean4 is newer than its .olean (the `lake build` above ran first).
# WebBuild always compiles to embed this invocation's engine-build.txt. The default
# (LAB_SKIP not set) is the full build; CI and release builds do not set it.
LAB_SKIP=${LAB_SKIP:-0}
LAB_REBUILD=0
LAB_NEWEST=
lab_module_current(){
  local olean="$BUILD/olean/$1.olean" c="$BUILD/ir/$1.c" src="$LAB/$1.lean" inc calls=0 paths=0
  # A compile of this module that did not end (killed, or failed) can leave a truncated .c: Lean
  # writes the .olean through a temporary file and a rename, but writes the .c in place.
  [ "$1" != "$LAB_INTERRUPTED" ] || return 1
  [ -s "$olean" ] && [ -s "$c" ] && [ "$olean" -nt "$src" ] && [ "$c" -nt "$src" ] || return 1
  [ -z "$LAB_NEWEST" ] || ! [ "$LAB_NEWEST" -nt "$olean" ] || return 1
  calls=$(grep -c -E 'include_(str|bytes)' "$src")
  while IFS= read -r inc; do
    [ -n "$inc" ] || continue
    paths=$((paths + 1))
    [ -e "$LAB/$inc" ] && [ "$olean" -nt "$LAB/$inc" ] || return 1
  done < <(grep -o -E 'include_(str|bytes) "[^"]*"' "$src" | sed -e 's/^[^"]*"//' -e 's/"$//')
  [ "$calls" = "$paths" ] || return 1
  # The formal tree: when its fingerprint (below) equals that of the last complete pass, no formal
  # .olean changed its bytes, so file times of the formal tree are not read.
  [ "$FORMAL_SAME" = 1 ] && return 0
  # .trace too: a module that Lake restores from its artifact cache (tools/lean-shared-cache.sh)
  # is a hard link that keeps the time of its first build, so only its new .trace is newer.
  [ -z "$(find "$PROJECT/.lake/build/lib/lean" \( -name '*.olean' -o -name '*.trace' \) -newer "$olean" -print -quit)" ]
}
# The formal tree's fingerprint (formal-fingerprint.py): the SHA-256 of the content hashes that Lake
# writes beside each .olean (`.olean.hash`). It is recorded after each complete pass of the lab
# modules (formal-fingerprint.txt). When it is equal at the next LAB_SKIP=1 run, the formal tree has
# the same .olean bytes as when the lab modules were last compiled, whatever the file times.
# Reason: on 2026-12-03 the first build with the cache settings in a tree built without them wrote
# 14 formal .trace files again, and the time rule then compiled every lab module again (1,568 s
# build). A changed .olean changes the fingerprint, and the time rule then decides, as before
# (tools/test_lab_formal_fingerprint.sh shows both cases). `none` (an .olean with no .hash): the time rule.
FORMAL_FP=$(python3 "$LAB/formal-fingerprint.py" "$PROJECT/.lake/build/lib/lean")
FORMAL_SAME=0
if [ "$LAB_SKIP" = 1 ] && [ "$FORMAL_FP" != none ] && [ -f "$BUILD/formal-fingerprint.txt" ] && [ "$(cat "$BUILD/formal-fingerprint.txt")" = "$FORMAL_FP" ]; then
  FORMAL_SAME=1
fi
[ "$LAB_SKIP" = 1 ] && echo "LAB_SKIP: formal tree fingerprint ${FORMAL_FP:0:16} $([ "$FORMAL_SAME" = 1 ] && echo 'equal to the last complete pass: formal file times not read' || echo 'not recorded or changed: file-time rule')"
rm -f "$BUILD/formal-fingerprint.txt"
# lab-compiling.txt names the module whose compile is running; it is removed when that compile
# ends with success. If it is present now, that compile did not end (container restart of
# 2026-12-03 23:39, a kill, a Lean error): that module and every module after it compile again.
LAB_INTERRUPTED=$(cat "$BUILD/lab-compiling.txt" 2>/dev/null || printf '')
[ -z "$LAB_INTERRUPTED" ] || echo "LAB_SKIP: the compile of $LAB_INTERRUPTED did not end in the last run: it and the modules after it compile again"
compile_lab_module(){
  local module="$1"
  printf 'LEAN %s %s%s\n' "$module" "$(date -u)" "${2:-}"
  printf '%s\n' "$module" > "$BUILD/lab-compiling.txt"
  lean -R "$LAB" -o "$BUILD/olean/$module.olean" -c "$BUILD/ir/$module.c" "$LAB/$module.lean"
  rm -f "$BUILD/lab-compiling.txt"
}
LAB_SKIPPED=0
for module in "${LAB_MODULES[@]}"; do
  if [ "$LAB_SKIP" = 1 ] && [ "$LAB_REBUILD" = 0 ] && [ "$module" != WebBuild ] && lab_module_current "$module"; then
    LAB_NEWEST="$BUILD/olean/$module.olean"
    LAB_SKIPPED=$((LAB_SKIPPED + 1))
    continue
  fi
  [ "$LAB_SKIP" = 1 ] && [ "$LAB_REBUILD" = 0 ] && printf 'LAB_SKIP: %s modules before %s were not compiled again\n' "$LAB_SKIPPED" "$module"
  LAB_REBUILD=1
  compile_lab_module "$module"
done
# Lean hygiene ratchet (issue 390; docs/designissues/2026-11-11-lean-hygiene-ratchet.md).
# LabHygiene.lean counts the unsafe, implemented_by, partial def, extern and opaque
# declarations Lean recorded for these modules and the L4Factoidal modules they import;
# its theorem lab_ratchet fails to compile when a count is above its baseline. It must
# import every module above; its counts become the build record's hygiene field.
# Not linked: no runtime code.
for module in "${LAB_MODULES[@]}"; do
  grep -qx "import $module" "$LAB/LabHygiene.lean" 2>/dev/null || { echo "LabHygiene.lean does not import $module: the hygiene ratchet would not see it; build refused" >&2; exit 1; }
done
printf 'LEAN LabHygiene %s\n' "$(date -u)"
if [ "$MODE" = --native ]; then
  lean -R "$LAB" -o "$BUILD/olean/LabHygiene.olean" "$LAB/LabHygiene.lean" | tee "$BUILD/hygiene.log"
  lean -R "$LAB" "$LAB/WebHttp1Hygiene.lean" | tee "$BUILD/hygiene-http1.log"
else
  lean -R "$LAB" "$LAB/LabHygiene.lean" | tee "$BUILD/hygiene.log"
fi
sed -n 's/^HYGIENE_JSON //p' "$BUILD/hygiene.log" > "$HYGIENE_JSON.tmp"
[ -s "$HYGIENE_JSON.tmp" ] || { echo 'LabHygiene.lean printed no HYGIENE_JSON line; build refused' >&2; exit 1; }
FRESH_COUNTS=$(format_hygiene_counts "$HYGIENE_JSON.tmp") || { echo 'LabHygiene.lean printed invalid HYGIENE_JSON; build refused' >&2; exit 1; }
write_engine_build "$FRESH_COUNTS" > "$ENGINE_BUILD.tmp"
if cmp -s "$ENGINE_BUILD" "$ENGINE_BUILD.tmp"; then
  rm -f "$ENGINE_BUILD.tmp"
  echo 'Fresh hygiene counts match the build record; no second Lean pass needed'
else
  mv "$ENGINE_BUILD.tmp" "$ENGINE_BUILD"
  AFTER=0
  for module in "${LAB_MODULES[@]}"; do
    [ "$module" = WebBuild ] && AFTER=1
    [ "$AFTER" = 1 ] || continue
    compile_lab_module "$module" ' (with hygiene counts)'
  done
fi
mv "$HYGIENE_JSON.tmp" "$HYGIENE_JSON"
# Every lab module is now compiled against this formal tree and the final build record.
[ "$FORMAL_FP" = none ] || printf '%s\n' "$FORMAL_FP" > "$BUILD/formal-fingerprint.txt"
# Test files: each is compiled with no output, so its #guard and #print axioms lines run in the
# interpreter. One TEST line each, so the build log names the work (these steps took about 310 s
# with no line of their own; issue 1390). IncrementalProofs: incremental equals full (issue 513),
# theorems about the tile edge lists and the retained compile; no runtime code.
LAB_TEST_FILES=(WebRenderTests WebRenderFontRequestsTests WebSystemFontsTests WebRenderScriptTests WebDocumentTests WebBrowserLayersTests WebRuntimePlanTests WebNativeSettingsTests WebRenderCurveTests
  SVGForgivingTests WebHitTests SVGTextTests SVGScriptTests IncrementalProofs SVGGradientTests SVGProfileTests
  SVGAnimateTests ImageTests ImageGIFTests SVGImageTests WebSparqlTests)
rm -f "$BUILD/ir/SVGRasterChecks.c"
if [ "$LAB_TESTS" = 1 ]; then
  for check in "${LAB_TEST_FILES[@]}"; do
    printf 'TEST %s %s\n' "$check" "$(date -u)"
    lean -R "$LAB" "$LAB/$check.lean"
  done
  # SVGRasterChecks: native code after the engine's objects are compiled (below). The other modes
  # link nothing, so the interpreter runs it here.
  printf 'TEST SVGRasterChecks %s %s\n' "$([ "$MODE" = --native ] && echo '(C; runs after the native link)' || echo '(interpreter)')" "$(date -u)"
  if [ "$MODE" = --native ]; then
    lean -R "$LAB" -c "$BUILD/ir/SVGRasterChecks.c" "$LAB/SVGRasterChecks.lean"
  else
    lean -R "$LAB" --run "$LAB/SVGRasterChecks.lean"
  fi
else
  echo "LAB_TESTS=0: ${#LAB_TEST_FILES[@]} Lean test files and SVGRasterChecks not run"
fi
printf 'LEAN WebRenderCLI %s\n' "$(date -u)"
lean -R "$LAB" -c "$BUILD/ir/WebRenderCLI.c" "$LAB/WebRenderCLI.lean"
# Enumerate exactly the project import closure, excluding the unrelated library.
python3 - "$PROJECT" "$BUILD/core-c-files.txt" "${CORE[@]}" <<'PY'
from pathlib import Path
import re,sys
project=Path(sys.argv[1]); seen=set(); order=[]
STD_IN_WASM=('Std.Data.','Std.Classes.','Std.Do.','Std.Time.')
def visit(module):
    if module in seen or not module.startswith('L4Factoidal.'): return
    seen.add(module); source=project/Path(*module.split('.')).with_suffix('.lean')
    for imported in re.findall(r'^import\s+(\S+)',source.read_text(),re.M):
        # The Wasm runtime holds Init and only these parts of Std (formal/lean4/Wasm/build-wasm.sh):
        # any other Std module, or Std whole, is an undefined initialize_Std* at the Wasm link.
        if (imported=='Std' or imported.startswith('Std.')) and not imported.startswith(STD_IN_WASM):
            sys.exit(f'{source}: import {imported}: the Wasm engine links only Std.Data, Std.Classes, Std.Do and the Std.Time modules of build-wasm.sh; import the module you use')
        visit(imported)
    order.append(str(project/'.lake/build/ir'/Path(*module.split('.')).with_suffix('.c')))
for module in sys.argv[3:]: visit(module)
Path(sys.argv[2]).write_text('\n'.join(order)+'\n')
PY
SOURCES=()
while IFS= read -r file; do SOURCES+=("$file"); done < "$BUILD/core-c-files.txt"
# HACL* for crypto.subtle (L4Factoidal/Crypto/WebHacl.lean; record
# docs/designissues/2026-11-09-hacl-web-crypto.md): the vendored, unmodified units the
# boundary ffi/hacl_webcrypto.c calls, and their link closure (BLAKE2 and MD5 for Hacl_HMAC.c).
# Portable C only: no Vale assembly, no vector units, so native and Wasm are the same code.
HACL="$ROOT/third_party/hacl"
HACL_SOURCES=("$PROJECT/ffi/hacl_webcrypto.c")
# The audio sink (formal/lean4/ffi/audio_sink.c, L4Factoidal/WebAudio/Sink.lean; issue 1169, plan
# docs/designissues/2026-11-26-foafnaut-audio-plan.md section 13): a ring and a consumer thread. It
# is built with the same flags as the HACL* units; the native build adds -pthread, the Wasm build
# takes its `__EMSCRIPTEN__` branch (every open fails, no thread symbol). No CoreAudio consumer yet.
HACL_SOURCES+=("$PROJECT/ffi/audio_sink.c")
# AES-GCM for crypto.subtle (L4Factoidal/Crypto/AesGcmNative.lean through WebCryptoKeys; issue 1551;
# skills/aes-hardware-only). The shim is compiled for every target: off x86-64 and under Emscripten it
# has no AES and refuses every call. Its EverCrypt and Vale units are added below for native x86-64
# only (VALE_SOURCES).
HACL_SOURCES+=("$PROJECT/ffi/hacl_aesgcm.c")
for unit in Hacl_Hash_SHA1 Hacl_Hash_SHA2 Hacl_Hash_SHA3 Hacl_HMAC Hacl_Hash_Blake2s Hacl_Hash_Blake2b Hacl_Hash_MD5 Hacl_Ed25519 \
  Hacl_Curve25519_51 Hacl_P256 Hacl_AEAD_Chacha20Poly1305 Hacl_Chacha20 Hacl_MAC_Poly1305 Hacl_Bignum Hacl_Bignum64 Hacl_RSAPSS Lib_Memzero0; do
  HACL_SOURCES+=("$HACL/src/$unit.c")
done
# libcrux ML-KEM for crypto.subtle (formal/lean4/ffi/libcrux_pqc.c, L4Factoidal/Crypto/PqNative.lean;
# owner 2026-12-09 "libcrux approved"; issue 1551; third_party/libcrux/PROVENANCE.md). Native only:
# the Wasm build compiles libcrux_pqc.c with -DL4PQ_REFUSE and no libcrux unit (not yet built for
# wasm32), so ML-KEM is refused there. Each libcrux unit takes libcrux's own include paths, which
# hold their own KaRaMeL headers, never HACL*'s.
LIBCRUX="$ROOT/third_party/libcrux/ml-kem"
LIBCRUX_INC=(-I "$LIBCRUX" -I "$LIBCRUX/internal" -I "$LIBCRUX/karamel/include" -I "$LIBCRUX/karamel/krmllib/dist/minimal")
LIBCRUX_SOURCES=("$PROJECT/ffi/libcrux_pqc.c")
for unit in libcrux_core libcrux_ct_ops libcrux_mlkem768_portable libcrux_mlkem1024_portable libcrux_mlkem_portable libcrux_sha3_portable; do
  LIBCRUX_SOURCES+=("$LIBCRUX/$unit.c")
done
for module in "${LAB_MODULES[@]}"; do SOURCES+=("$BUILD/ir/$module.c"); done
# The C files that the native build compiles besides core-c-files.txt and ir/*.c, listed on EVERY run
# (compile-commands.txt holds only the files that this run compiled): tools/ios/build-device.sh
# reads it. One line each: kind, file, then -I words. kind `lean` is Lean C, `hand` is hand-written C.
EXTRA_LIST="$BUILD/native-extra-c-files.txt"
: > "$EXTRA_LIST"
for module in "${NATIVE_HTTP_MODULES[@]}"; do printf 'lean\t%s\n' "$PROJECT/.lake/build/ir/${module//.//}.c" >> "$EXTRA_LIST"; done
for source in "${HACL_SOURCES[@]}"; do printf 'hand\t%s\t-I\t%s\n' "$source" "$HACL/include" >> "$EXTRA_LIST"; done
for source in "${LIBCRUX_SOURCES[@]}"; do (IFS=$'\t'; printf 'hand\t%s\t%s\n' "$source" "${LIBCRUX_INC[*]}") >> "$EXTRA_LIST"; done
printf 'hand\t%s\n' "$LAB/web_http1_shim.c" "$LAB/web_render_shim.c" >> "$EXTRA_LIST"
if [ "$MODE" = --source-only ]; then
  publish_lake_targets
  echo 'WEB_RENDER_SOURCE_RC=0'
  exit 0
fi
TOOLCHAIN=$(lean --print-prefix)
# Public C entry points of web_render_shim.c, with the linker's leading underscores.
SHIM_EXPORTS=(
  _web_render_call _web_render_rdf_call _web_render_font_call _web_render_font_requests_call
  _web_document_call _web_document_call_bin _web_document_font_call_bin _web_document_image_call_bin
  _web_document_decode_call_bin _web_document_decode2_call_bin _web_resource_decode_call_bin _web_render_hit _web_render_free
  _web_session_new _web_session_free _web_session_call _web_session_call_bin _web_session_font_call_bin
  _web_session_image_call_bin _web_session_hit _web_session_new_task _web_session_close _web_session_cancel
)
# Fails the build if GNU MP reached a linked binary (issue 393).
assert_no_gmp(){
  if nm "$1" 2>/dev/null | grep -q '__gmp'; then
    echo "GNU MP symbols in $1 ($(nm "$1" 2>/dev/null | grep -c '__gmp')), expected none" >&2
    exit 1
  fi
  echo "NO_GMP $(basename "$1"): nm shows no __gmp symbol"
}
if [ "$MODE" = --native ]; then
  # FOAFNAUT_NATIVE_LTO=1 (macOS; off by default): ThinLTO across the engine's C and the units of
  # Lean's runtime that an allocation and a free pass through (build-leanrt-no-gmp.sh, LEANRT_LTO).
  # The shipped build calls mi_malloc_small, lean_dec_ref_cold, lean_del_core and mi_free across
  # the library boundary for every cell; inlined, the library corpus runs in 0.85 of the time and
  # a held-out Test262 selection in 0.77 to 0.88 (docs/designissues/2026-11-16-lean-memory-overhead.md,
  # section D). The engine's C is then compiled by the system clang with leanc's own flags
  # (`leanc --print-cflags`: among them -ffp-contract=off and -fvisibility=hidden), because the
  # system linker reads only its own compiler's bitcode. The library grows by about 5%, so it is
  # checked under its own budget name until a budget for it is recorded.
  NATIVE_LTO=0
  [ "${FOAFNAUT_NATIVE_LTO:-0}" = 1 ] && [ "$(uname -s)" = Darwin ] && NATIVE_LTO=1
  LTO_LINK=()
  [ "$NATIVE_LTO" = 1 ] && LTO_LINK=(-flto=thin)
  echo "NATIVE_LTO=$NATIVE_LTO"
  OBJECTS=()
  # C skip rule, only with LAB_SKIP=1 (issue 1390): an object is not compiled again when it is
  # newer than its C source and than lean_no_heartbeat.h, and the flags record of the last
  # complete compile (obj-native/flags.txt) is the same as now. The record is written after all
  # compiles of a run passed, by every build; with no record, every file is compiled.
  NATIVE_FLAGS="lto=$NATIVE_LTO cc=${CC:-cc} toolchain=$TOOLCHAIN flags=-O3,-DNDEBUG,no-heartbeat"
  NATIVE_FLAGS_SAME=0
  [ "$LAB_SKIP" = 1 ] && [ -f "$BUILD/obj-native/flags.txt" ] && [ "$(cat "$BUILD/obj-native/flags.txt")" = "$NATIVE_FLAGS" ] && NATIVE_FLAGS_SAME=1
  rm -f "$BUILD/obj-native/flags.txt"
  NATIVE_SKIPPED=0
  for source in "${SOURCES[@]}" "$BUILD/ir/WebRenderCLI.c"; do
    name=$(basename "$source" .c)
    # Prefix project paths to avoid names colliding with lab modules.
    case "$source" in *'/.lake/'*) name="Core_$(echo "$source" | sed 's|.*/ir/||;s|/|_|g;s|\.c$||')";; esac
    object="$BUILD/obj-native/$name.o"
    # A formal-tree .c restored from Lake's artifact cache keeps the time of its first build;
    # its module's .trace is new (same reason as in lab_module_current).
    trace="${source/\/.lake\/build\/ir\///.lake/build/lib/lean/}"; trace="${trace%.c}.trace"
    if [ "$NATIVE_FLAGS_SAME" = 1 ] && [ -s "$object" ] && [ "$object" -nt "$source" ] && [ "$object" -nt "$LAB/lean_no_heartbeat.h" ] && { [ ! -e "$trace" ] || [ "$object" -nt "$trace" ]; }; then
      NATIVE_SKIPPED=$((NATIVE_SKIPPED + 1))
      OBJECTS+=("$object")
      continue
    fi
    printf 'NATIVE %s %s\n' "$name" "$(date -u)"
    # -O3 -DNDEBUG as Lake compiles Lean's C. Without NDEBUG every inline function of
    # lean.h that reads an object (lean_ctor_get, lean_array_get_core, ...) runs its
    # assert: the native library ran WasmVM at half the speed of the Wasm engine
    # (fib 58 against 119 million instructions a second; WasmVM record, "In the Foafnaut
    # engine").
    # No heartbeat count at each allocation (lean_no_heartbeat.h): the engine never reads it.
    if [ "$NATIVE_LTO" = 1 ]; then
      # shellcheck disable=SC2046  # leanc's flags are separate words
      compile_bg ${LAUNCH[@]+"${LAUNCH[@]}"} "${CC:-cc}" $(leanc --print-cflags) -Wno-unused-command-line-argument -O3 -DNDEBUG -flto=thin -include "$LAB/lean_no_heartbeat.h" -Dlean_inc_heartbeat=foafnaut_no_heartbeat -c "$source" -o "$object"
    else
    compile_bg ${LAUNCH[@]+"${LAUNCH[@]}"} leanc -O3 -DNDEBUG -include "$LAB/lean_no_heartbeat.h" -Dlean_inc_heartbeat=foafnaut_no_heartbeat -c "$source" -o "$object"
    fi
    OBJECTS+=("$object")
  done
  # HACL* units and their shims: gcc where a real gcc exists (tools/hacl-cc.sh; issue 1200, clang
  # x86-64 adds a branch on secret data in the bignum reduction; a clang x86-64 shim refuses RSA
  # private-key operations, formal/lean4/ffi/l4_hacl_ct_policy.h).
  HACL_CC="$("$ROOT/tools/hacl-cc.sh")"
  printf 'NATIVE HACL* compiler: %s\n' "$HACL_CC"
  for source in "${HACL_SOURCES[@]}"; do
    object="$BUILD/obj-native/hacl_$(basename "$source" .c).o"
    printf 'NATIVE %s %s\n' "$(basename "$source" .c)" "$(date -u)"
    # -fPIC: these objects also go into the Linux shared library, and Hacl_RSAPSS.c and
    # Hacl_Hash_SHA3.c name `stderr` (KaRaMeL's error print), which a shared object must reach
    # through the GOT ("relocation R_X86_64_PC32 cannot be used against symbol 'stderr'").
    compile_bg ${LAUNCH[@]+"${LAUNCH[@]}"} "$HACL_CC" -O3 -DNDEBUG -fPIC -pthread -I "$HACL/include" -I "$TOOLCHAIN/include" -c "$source" -o "$object"
    OBJECTS+=("$object")
  done
  # HACL* Vale AES-GCM: EverCrypt's AEAD and CPU detection and the Vale assembly, native x86-64
  # Linux and macOS only (the same units as libl4hacl in formal/lean4/lakefile.lean).
  if [ "$(uname -m)" = x86_64 ]; then
    case "$(uname -s)" in Darwin) VALE_FLAVOUR=darwin ;; *) VALE_FLAVOUR=linux ;; esac
    VALE_SOURCES=("$HACL/src/EverCrypt_AEAD.c" "$HACL/src/EverCrypt_AutoConfig2.c" "$HACL/src/EverCrypt_Chacha20Poly1305.c"
      "$HACL/vale/src/aesgcm-x86_64-$VALE_FLAVOUR.S" "$HACL/vale/src/cpuid-x86_64-$VALE_FLAVOUR.S")
    for source in "${VALE_SOURCES[@]}"; do
      base="$(basename "$source")"; object="$BUILD/obj-native/vale_${base%.*}.o"
      printf 'NATIVE %s %s\n' "$base" "$(date -u)"
      compile_bg ${LAUNCH[@]+"${LAUNCH[@]}"} "$HACL_CC" -O2 -DNDEBUG -fPIC -I "$HACL/include" -I "$PROJECT/ffi/hacl_vale_config" -c "$source" -o "$object"
      OBJECTS+=("$object")
    done
  fi
  for source in "${LIBCRUX_SOURCES[@]}"; do
    object="$BUILD/obj-native/libcrux_$(basename "$source" .c).o"
    printf 'NATIVE %s %s\n' "$(basename "$source" .c)" "$(date -u)"
    compile_bg ${LAUNCH[@]+"${LAUNCH[@]}"} "$HACL_CC" -std=gnu11 -O3 -DNDEBUG -fPIC -pthread "${LIBCRUX_INC[@]}" -I "$TOOLCHAIN/include" -c "$source" -o "$object"
    OBJECTS+=("$object")
  done
  # The native test program's own object (not in OBJECTS: neither the engine nor the library holds it).
  CHECKS_OBJECT=
  if [ "$LAB_TESTS" = 1 ]; then
    CHECKS_OBJECT="$BUILD/obj-native/SVGRasterChecks.o"
    printf 'NATIVE SVGRasterChecks %s\n' "$(date -u)"
    if [ "$NATIVE_LTO" = 1 ]; then
      # shellcheck disable=SC2046  # leanc's flags are separate words
      compile_bg ${LAUNCH[@]+"${LAUNCH[@]}"} "${CC:-cc}" $(leanc --print-cflags) -Wno-unused-command-line-argument -O3 -DNDEBUG -flto=thin -include "$LAB/lean_no_heartbeat.h" -Dlean_inc_heartbeat=foafnaut_no_heartbeat -c "$BUILD/ir/SVGRasterChecks.c" -o "$CHECKS_OBJECT"
    else
      compile_bg ${LAUNCH[@]+"${LAUNCH[@]}"} leanc -O3 -DNDEBUG -include "$LAB/lean_no_heartbeat.h" -Dlean_inc_heartbeat=foafnaut_no_heartbeat -c "$BUILD/ir/SVGRasterChecks.c" -o "$CHECKS_OBJECT"
    fi
  fi
  compile_wait
  [ "$LAB_SKIP" = 1 ] && echo "LAB_SKIP: $NATIVE_SKIPPED C objects were not compiled again"
  printf '%s\n' "$NATIVE_FLAGS" > "$BUILD/obj-native/flags.txt"
  # The audio sink's `coreaudio` consumer (audio_sink.c, built here without L4_AUDIO_NO_DEVICE)
  # calls AudioToolbox (the default output unit) and CoreAudio (the device's rate and latency).
  AUDIO_FRAMEWORKS=()
  [ "$(uname -s)" = Darwin ] && AUDIO_FRAMEWORKS=(-framework AudioToolbox -framework CoreAudio)
  # The audio sink's entry points are in the library's objects (the Lean externs of Sink.lean).
  # grep reads all of nm's output (not -q): an early exit would end nm with SIGPIPE under pipefail.
  nm "$BUILD/obj-native/hacl_audio_sink.o" | grep ' T _\{0,1\}l4_audio_sink_open$' >/dev/null
  echo "AUDIO_SINK_SYMBOLS: nm shows l4_audio_sink_open in $(basename "$BUILD/obj-native/hacl_audio_sink.o")"
  LEANLIB="$TOOLCHAIN/lib/lean"
  # Native macOS builds link Lean's runtime without GNU MP (issue 393): see
  # build-leanrt-no-gmp.sh. The Linux library does too (below); the Linux web-render-native
  # program still links through leanc with GMP (not yet changed).
  if [ "$(uname -s)" = Darwin ]; then
    LEANRT=$(LEANRT_LTO="$NATIVE_LTO" "$LAB/build-leanrt-no-gmp.sh" "$TOOLCHAIN" "$LAB/.build/leanrt-no-gmp" | tail -1)
    "${CC:-cc}" -O3 ${LTO_LINK[@]+"${LTO_LINK[@]}"} -o "$BUILD/web-render-native" "${OBJECTS[@]}" \
      "$LEANLIB/libInit.a" "$LEANLIB/libStd.a" "$LEANLIB/libleancpp.a" "$LEANRT" \
      -L"$TOOLCHAIN/lib" -luv -lc++ ${AUDIO_FRAMEWORKS[@]+"${AUDIO_FRAMEWORKS[@]}"} -Wl,-dead_strip 2>&1 | { grep -v "was built for newer .macOS. version" >&2 || true; }
    assert_no_gmp "$BUILD/web-render-native"
  else
    leanc -O3 -o "$BUILD/web-render-native" "${OBJECTS[@]}"
  fi
  echo "WEB_RENDER_NATIVE=$BUILD/web-render-native"
  # SVGRasterChecks (issue 1390): the CPU raster's differential checks, compiled code linked as
  # web-render-native is, with its own main in place of WebRenderCLI's. A failed check stops the build.
  rm -f "$BUILD/svg-raster-checks"
  if [ -n "$CHECKS_OBJECT" ]; then
    CHECKS_OBJECTS=()
    for object in "${OBJECTS[@]}"; do [ "$(basename "$object")" = WebRenderCLI.o ] || CHECKS_OBJECTS+=("$object"); done
    CHECKS_OBJECTS+=("$CHECKS_OBJECT")
    if [ "$(uname -s)" = Darwin ]; then
      "${CC:-cc}" -O3 ${LTO_LINK[@]+"${LTO_LINK[@]}"} -o "$BUILD/svg-raster-checks" "${CHECKS_OBJECTS[@]}" \
        "$LEANLIB/libInit.a" "$LEANLIB/libStd.a" "$LEANLIB/libleancpp.a" "$LEANRT" \
        -L"$TOOLCHAIN/lib" -luv -lc++ ${AUDIO_FRAMEWORKS[@]+"${AUDIO_FRAMEWORKS[@]}"} -Wl,-dead_strip 2>&1 | { grep -v "was built for newer .macOS. version" >&2 || true; }
    else
      leanc -O3 -o "$BUILD/svg-raster-checks" "${CHECKS_OBJECTS[@]}"
    fi
    printf 'TEST SVGRasterChecks (native) %s\n' "$(date -u)"
    CHECKS_RC=0
    "$BUILD/svg-raster-checks" || CHECKS_RC=$?
    [ "$CHECKS_RC" = 0 ] || { echo "SVGRasterChecks failed (exit $CHECKS_RC; the FAIL lines are above); build refused" >&2; exit 1; }
  fi
  # The same objects and the Wasm C shim, as a library the desktop app opens through FFI.
  # Native output is the same bytes as Wasm output (native_html_test.ts checks this).
  LIBRARY_OBJECTS=()
  for object in "${OBJECTS[@]}"; do [ "$(basename "$object")" = WebRenderCLI.o ] || LIBRARY_OBJECTS+=("$object"); done
  # Only the native shared library links the HTTP codec. Its Std dependency is
  # already in the linked toolchain archive; do not place it in shared CORE.
  for module in "${NATIVE_HTTP_MODULES[@]}"; do
    source="$PROJECT/.lake/build/ir/${module//.//}.c"
    object="$BUILD/obj-native/${module//./_}.o"
    compile_bg ${LAUNCH[@]+"${LAUNCH[@]}"} leanc -O3 -DNDEBUG -fPIC -c "$source" -o "$object"
    LIBRARY_OBJECTS+=("$object")
  done
  object="$BUILD/obj-native/web_http1_shim.o"
  compile_bg ${LAUNCH[@]+"${LAUNCH[@]}"} "${CC:-cc}" -O3 -DNDEBUG -fPIC -I "$TOOLCHAIN/include" \
    -c "$LAB/web_http1_shim.c" -o "$object"
  LIBRARY_OBJECTS+=("$object")
  compile_wait
  if [ "$LAB_CCACHE" = 1 ]; then
    # awk, not grep -c: grep exits 1 when it counts 0, which set -e would take as a failure.
    CCACHE_HITS=$(awk '/^(direct|preprocessed)_cache_hit$/ {n++} END {print n+0}' "$CCACHE_STATSLOG")
    CCACHE_MISSES=$(awk '$0 == "cache_miss" {n++} END {print n+0}' "$CCACHE_STATSLOG")
    echo "LAB_CCACHE: native C compiles: $CCACHE_HITS hits, $CCACHE_MISSES misses (cache $(ccache -k cache_dir))"
  fi
  case "$(uname -s)" in
    Darwin)
      LIBRARY="$BUILD/engines/libweb-render.dylib"
      SHARED=(-dynamiclib -Wl,-dead_strip -lc++ ${AUDIO_FRAMEWORKS[@]+"${AUDIO_FRAMEWORKS[@]}"})
      # Exports are dead-strip roots. Keep the shim ABI and let ld discard unused engine internals.
      for symbol in "${SHIM_EXPORTS[@]}" _web_render_plan _web_http1_start _web_http1_receive _web_http1_free _web_http1_stream_start _web_http1_stream_step _web_http2_start _web_http2_receive _web_http_codec; do SHARED+=("-Wl,-exported_symbol,$symbol"); done
      ;;
    Linux) LIBRARY="$BUILD/engines/libweb-render.so";;
    *) LIBRARY="";;
  esac
  native_http1_test() {
    "${CC:-cc}" -O2 "$LAB/web_http1_transcript_test.c" "$1" -o "$BUILD/web-http1-transcript"
    "$BUILD/web-http1-transcript"
    "${CC:-cc}" -O2 "$LAB/web_http1_stream_transcript_test.c" "$1" -o "$BUILD/web-http1-stream-transcript"
    "$BUILD/web-http1-stream-transcript"
  }
  # Linux makes the library for Textnaut and the WPT runner (tests/browser-wpt/testharness-run.ts
  # --native-engine). It is self-contained: Lean's runtime, Init, Std, libuv and libc++ are
  # linked in statically, so no Lean toolchain is needed at run time. The runtime is the
  # GMP-free one of build-leanrt-no-gmp.sh, with initial-exec thread-local storage (the
  # toolchain's libleanrt.a uses local-exec, which a shared object can not hold). leanc links
  # it, so it is linked against the toolchain's old glibc and runs on older systems too.
  # --exclude-libs keeps the archives' symbols out of the dynamic table: only the shim's
  # entry points are exported. The check below fails the build if the library would need
  # anything beyond the C library.
  if [ "$(uname -s)" = Linux ]; then
  mkdir -p "$BUILD/engines"
  LEANRT=$("$LAB/build-leanrt-no-gmp.sh" "$TOOLCHAIN" "$LAB/.build/leanrt-no-gmp" | tail -1)
  "${CC:-cc}" -O3 -DNDEBUG -fPIC -I "$TOOLCHAIN/include" -c "$LAB/web_render_shim.c" -o "$BUILD/obj-native/web_render_shim.o"
  leanc -shared -O3 -o "$LIBRARY" -Wl,--as-needed "${LIBRARY_OBJECTS[@]}" "$BUILD/obj-native/web_render_shim.o" \
    "$LEANLIB/libInit.a" "$LEANLIB/libStd.a" "$LEANLIB/libleancpp.a" "$LEANRT" \
    "$TOOLCHAIN/lib/libuv.a" "$TOOLCHAIN/lib/libc++.a" "$TOOLCHAIN/lib/libc++abi.a" "$TOOLCHAIN/lib/libunwind.a" \
    -Wl,--exclude-libs,ALL -Wl,-Bsymbolic -Wl,--gc-sections -Wl,--no-undefined -lpthread -ldl -lm
  assert_no_gmp "$LIBRARY"
  # Only C library dependencies, and no run path into a toolchain.
  NEEDED=$(readelf -dW "$LIBRARY" | sed -n 's/.*(NEEDED).*\[\(.*\)\]/\1/p' | sort | tr '\n' ' ')
  for lib in $NEEDED; do
    case "$lib" in libc.so.*|libm.so.*|libdl.so.*|libpthread.so.*|librt.so.*|ld-linux*) ;;
      *) echo "$LIBRARY needs $lib; it must need only the C library (NEEDED: $NEEDED)" >&2; exit 1;; esac
  done
  if readelf -dW "$LIBRARY" | grep -E 'R(UN)?PATH' | grep -q -v 'ORIGIN'; then
    echo "$LIBRARY has a run path outside its own directory: $(readelf -dW "$LIBRARY" | grep -E 'R(UN)?PATH')" >&2; exit 1
  fi
  echo "SELF_CONTAINED $(basename "$LIBRARY"): NEEDED $NEEDED"
  native_http1_test "$LIBRARY"
  echo "WEB_RENDER_LIBRARY=$LIBRARY"
  elif [ "$(uname -s)" = Darwin ]; then
  "${CC:-cc}" -O3 -DNDEBUG -I "$TOOLCHAIN/include" -c "$LAB/web_render_shim.c" -o "$BUILD/obj-native/web_render_shim.o"
  # Static Lean runtime from the same toolchain: the library needs no Lean at run time.
  "${CC:-cc}" -O2 ${LTO_LINK[@]+"${LTO_LINK[@]}"} -o "$LIBRARY" "${LIBRARY_OBJECTS[@]}" "$BUILD/obj-native/web_render_shim.o" \
    "$LEANLIB/libInit.a" "$LEANLIB/libStd.a" "$LEANLIB/libleancpp.a" "$LEANRT" \
    -L"$TOOLCHAIN/lib" -luv "${SHARED[@]}" 2>&1 | { grep -v "was built for newer .macOS. version" >&2 || true; }
  assert_no_gmp "$LIBRARY"
  native_http1_test "$LIBRARY"
  echo "WEB_RENDER_LIBRARY=$LIBRARY"
  fi
else
  RUNTIME=${FACTOIDAL_WASM_RUNTIME_CACHE:?Set verified Lean 4.33.1 runtime cache path}
  hash_file(){ shasum -a 256 "$1" | cut -d' ' -f1; }
  source="$RUNTIME/lean4-src/src/runtime/object.cpp"
  object="$RUNTIME/rt-obj/object.o"
  witness="$RUNTIME/rt-obj/object.wasm32-string-list.sha256"
  [ -s "$witness" ] && [ -s "$RUNTIME/core-obj/Init.o" ] && [ -s "$RUNTIME/rt-obj/mimalloc_static.o" ]
  grep -q 'wasm32 patch (build-wasm.sh step 1b)' "$source"
  [ "$(cat "$witness")" = "$(printf 'wasm32-string-list-v1\n%s\n%s\n' "$(hash_file "$source")" "$(hash_file "$object")")" ]
  for pair in 'MAJOR 4' 'MINOR 33' 'PATCH 1'; do
    read -r part value <<< "$pair"
    grep -q "^#define LEAN_VERSION_$part $value$" "$RUNTIME/wasm-include/lean/version.h"
  done
  printf '%s\n' "$RUNTIME" > "$BUILD/runtime-path.txt"
  cp "$witness" "$BUILD/runtime-object-witness.txt"
  OBJECTS=()
  FLAGS=(-O2 -DNDEBUG -DLEAN_EMSCRIPTEN -fwasm-exceptions -I "$RUNTIME/wasm-include" -I "$TOOLCHAIN/include")
  # Lean emits a Nat literal below 2^63 with no reference counting (a scalar on the 64-bit
  # machine that compiles it); on wasm32 one of 2^31 or more is a heap object that its
  # owners free twice. tools/wasm32-nat-literals.py makes each such literal persistent (record
  # 2026-11-08-lean-js-engine.md, section 17): our modules here, the toolchain's Init and Std
  # modules below.
  NAMES=()
  for source in "${SOURCES[@]}" "$LAB/web_render_shim.c"; do
    name=$(basename "$source" .c)
    case "$source" in *'/.lake/'*) name="Core_$(echo "$source" | sed 's|.*/ir/||;s|/|_|g;s|\.c$||')";; esac
    NAMES+=("$name=$source")
  done
  COMPILE=()
  while IFS= read -r file; do COMPILE+=("$file"); done < <(python3 "$ROOT/tools/wasm32-nat-literals.py" --batch "$BUILD/wasm32-src" "${NAMES[@]}")
  # The gate: no file that is compiled for wasm32 keeps such a literal.
  python3 "$ROOT/tools/wasm32-nat-literals.py" --check "${COMPILE[@]}"
  for i in "${!NAMES[@]}"; do
    name=${NAMES[$i]%%=*}
    object="$BUILD/obj-wasm/$name.o"
    printf 'WASM %s %s\n' "$name" "$(date -u)"
    compile_bg emcc "${FLAGS[@]}" -c "${COMPILE[$i]}" -o "$object"
    OBJECTS+=("$object")
  done
  # The runtime cache's Init and Std objects with such literals, compiled again from its C
  # with the flags of build-wasm.sh (step 4); CORE_OBJECTS is the cache's list with these in place.
  CORE_NAMES=()
  for source in "$RUNTIME/core-c/"*.c; do CORE_NAMES+=("$(basename "$source" .c)=$source"); done
  mkdir -p "$BUILD/obj-wasm/core"
  CORE_OBJECTS=()
  i=0
  while IFS= read -r file; do
    name=${CORE_NAMES[$i]%%=*}; i=$((i+1))
    if [ "$file" = "$RUNTIME/core-c/$name.c" ]; then CORE_OBJECTS+=("$RUNTIME/core-obj/$name.o"); continue; fi
    printf 'WASM core %s %s\n' "$name" "$(date -u)"
    emcc -O3 -DNDEBUG -DLEAN_EMSCRIPTEN -fwasm-exceptions -I "$RUNTIME/wasm-include" -I "$TOOLCHAIN/include" -c "$file" -o "$BUILD/obj-wasm/core/$name.o"
    CORE_OBJECTS+=("$BUILD/obj-wasm/core/$name.o")
  done < <(python3 "$ROOT/tools/wasm32-nat-literals.py" --batch "$BUILD/wasm32-src/core" "${CORE_NAMES[@]}")
  python3 "$ROOT/tools/wasm32-nat-literals.py" --check "$BUILD/wasm32-src/core/"*.c
  [ "${#CORE_OBJECTS[@]}" = "$(ls "$RUNTIME/core-obj/"*.o | wc -l | tr -d ' ')" ] || { echo 'core objects and core C differ in the runtime cache' >&2; exit 1; }
  for source in "${HACL_SOURCES[@]}"; do
    object="$BUILD/obj-wasm/hacl_$(basename "$source" .c).o"
    printf 'WASM %s %s\n' "$(basename "$source" .c)" "$(date -u)"
    compile_bg emcc "${FLAGS[@]}" -I "$HACL/include" -c "$source" -o "$object"
    OBJECTS+=("$object")
  done
  printf 'WASM libcrux_pqc (refusing, -DL4PQ_REFUSE) %s\n' "$(date -u)"
  compile_bg emcc "${FLAGS[@]}" -DL4PQ_REFUSE -c "$PROJECT/ffi/libcrux_pqc.c" -o "$BUILD/obj-wasm/libcrux_pqc_refuse.o"
  OBJECTS+=("$BUILD/obj-wasm/libcrux_pqc_refuse.o")
  compile_wait
  # Link at -O3 (wasm-opt -O3): 3.8 % less over gzip (6.20 -> 5.97 MB) for everyone who loads the Hub,
  # the same time to first frame and a few percent less stack per call (2026-11-09).
  em++ -O3 -DNDEBUG -fwasm-exceptions --no-entry "${OBJECTS[@]}" "${CORE_OBJECTS[@]}" "$RUNTIME/rt-obj/"*.o \
    -o "$BUILD/engines/web-render.mjs" -sMODULARIZE=1 -sEXPORT_ES6=1 -sINVOKE_RUN=0 \
    -sEXPORTED_FUNCTIONS="$(IFS=,; printf '%s' "${SHIM_EXPORTS[*]},_malloc,_free")" \
    -sEXPORTED_RUNTIME_METHODS=ccall,UTF8ToString,HEAPU8,stackSave,stackRestore \
    -sALLOW_MEMORY_GROWTH=1 -sSTACK_SIZE=4MB -sENVIRONMENT=node,web,worker -sASSERTIONS=1 \
    -Wl,--Map="$BUILD/engines/web-render.map"
  emcc "${FLAGS[@]}" -c "$LAB/render_plan_shim.c" -o "$BUILD/obj-wasm/render_plan_shim.o"
  em++ -O2 -DNDEBUG -fwasm-exceptions --no-entry "$BUILD/obj-wasm/RenderPlan.o" "$BUILD/obj-wasm/render_plan_shim.o" "${CORE_OBJECTS[@]}" "$RUNTIME/rt-obj/"*.o \
    -o "$BUILD/engines/render-plan.mjs" -sMODULARIZE=1 -sEXPORT_ES6=1 -sINVOKE_RUN=0 \
    -sEXPORTED_FUNCTIONS=_render_plan,_render_plan_free -sEXPORTED_RUNTIME_METHODS=ccall,UTF8ToString \
    -sALLOW_MEMORY_GROWTH=1 -sSTACK_SIZE=4MB -sENVIRONMENT=node,web,worker -sASSERTIONS=1
  echo "WEB_RENDER_WASM=$BUILD/engines/web-render.mjs"
fi
[ "$MODE" = --native ] && node "$LAB/web-render/check-budget.mjs" "$BUILD/web-render-native"
# Size and link content of the engine (tools/binary-budget.py, issue 551): no Lean.Elab/Lean.Meta
# code, at most 2 % above the recorded size for this platform.
if [ "$MODE" = --native ] && [ -n "${LIBRARY:-}" ]; then
  BUDGET_NAME=$(basename "$LIBRARY")
  [ "${NATIVE_LTO:-0}" = 1 ] && BUDGET_NAME="libweb-render-lto.dylib"
  python3 "$ROOT/tools/binary-budget.py" check "$BUDGET_NAME=$LIBRARY"
elif [ "$MODE" = --wasm ]; then
  # Retain module attribution in the log even when the size budget fails below.
  # The map describes the link before wasm-opt; --wasm also reports final sections.
  if ! python3 "$ROOT/tools/wasm-size-profile.py" "$BUILD/engines/web-render.map" \
      --wasm "$BUILD/engines/web-render.wasm" --by module --top 25; then
    echo 'WARNING: browser Wasm size profile failed; the binary budget check still follows.' >&2
  fi
  python3 "$ROOT/tools/binary-budget.py" check "web-render.wasm=$BUILD/engines/web-render.wasm"
fi
python3 "$LAB/web-render/write-witness.py" "$MODE"
publish_lake_targets
if [ "$LAB_TESTS" = 1 ]; then
  printf 'WEB_RENDER_BUILD_RC=0 %s\n' "$(date -u)"
else
  printf 'WEB_RENDER_BUILD_RC=0 %s (tests not run: LAB_TESTS=0)\n' "$(date -u)"
fi
