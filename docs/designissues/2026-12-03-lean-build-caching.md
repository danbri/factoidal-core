# Lean build caches: what is in use, what is not (2026-12-03)

Owner, 2026-12-03, verbatim: "Are we doing all the lean build caching that we can? Lake etc
tooling i mean".

Answer: no. One cache is in use inside each checkout. Four that the tools give are not in use.
This record lists them with the measured cost of a full build, and names one CI check that
needs a compile and so limits where a cache can go. Tracking:
https://github.com/danbri/factoidal-core/issues/1390 (lab build compiles all lab modules each
build).

Scope: the Lean tree `formal/lean4` (a Lake project), the 63 lab modules of
`labs/demos/foafnaut` (not a Lake project), and the C that Lean generates for the two. The
toolchain is Lean 4 v4.33.1.

## 1. The measured cost of a full build

One full build of the engine library on the cloud machine (4 cores), commit 2296c1e57,
2026-12-03, with two other builds on the machine at the same time: 67 minutes.

| Phase | Time | What |
|---|---|---|
| Lean, lab modules | 1,344 s | 63 modules, one after the other, by `build-web-render.sh` |
| C compile | 2,587 s | 708 objects (the lab's C and the formal tree's C as `Core_L4Factoidal_*`) |
| Link and the rest | about 90 s | |

- One lab module is 47% of the Lean time: `SVGRaster` 638 s. Then `WebPaint` 98 s,
  `WebRender` 51 s, `WebDocument` 51 s, `SVG` 32 s, `WebShell` 28 s.
- Correction, 2026-12-03 (the coordinator's error): this record first gave `RenderPlan` 310 s.
  That number is the time from the last `LEAN RenderPlan` line of the log (19:44:40, the pass
  "with hygiene counts") to the first C compile line (19:49:50). `RenderPlan` compiles in 3 s
  (log) and 2.1 s (profile, section 6.C2). The step that takes those 310 s has no line in the
  log and is not identified yet. Method that gave the wrong number: the time between two log
  lines was given to the module of the first line, with no check that the next line was the
  next module. Section 6.C2 has the cause of the `SVGRaster` time: 843 s of 847 s are `#guard`
  tests run by the Lean interpreter.
- The longest chain of imports in the lab is 884 s. A compile in import order on 4 cores has
  this as its lower limit; the serial order takes 1,344 s.
- Three C files are large: `Style.c` 10.0 MB, `Layout.c` 5.6 MB, `BoxPosition.c` 1.5 MB.
  `Layout.c` took more than 13 minutes at `-O3` with the machine under load.
- Each agent worktree has its own `formal/lean4/.lake` of 1.6 GB (three on 2026-12-03).

The time of `lake build` for the formal tree from nothing was not measured on this day.

## 2. In use

1. **Lake's own incremental build, inside one checkout.** `lake build` compiles a module again
   only when its inputs changed (Lake compares hashes of the inputs with the trace file of the
   module). It does not help a second checkout or a new container.
2. **`LAB_SKIP=1` in `build-web-render.sh`** (from 2026-12-03). A lab module and a C object are
   not compiled again when the output is newer than the source. The rule is file time, not
   content. A change in the formal tree compiles all lab modules again.
   Measured 2026-12-03 (commit 7ce7e5d4b on the build directory of 2296c1e57, load 6 to 7):
   8 min 32 s from the build slot to the link, with 55 lab modules and 681 C objects skipped,
   against 67 minutes for the full build of section 1.
3. **`tools/lab-precheck.py`.** Compiles only the changed lab modules against a copy of the
   last build's `.olean` files. It is a check before a build, not a build.
4. **The device build on the Mac** keeps its objects between builds (`lean-source-skip.sh`).
5. **`danbri/factoidal-builds`** keeps the Lean runtime and core library for wasm32 on its
   `toolchain-cache` branch (`skills/session-restore`). Its other Lean caches were not read for
   this record.

## 3. Not in use

1. **Lake's local artifact cache.** Lake 4.33.1 has a cache of build outputs by content, shared
   by all checkouts of one user (directory `LAKE_CACHE_DIR`). Lake's default for a package is
   "can use artifacts from the cache, but cannot write to it", so nothing is put in it today.
   `LAKE_ARTIFACT_CACHE=true` (or `enableArtifactCache` in the lakefile) lets a build write.
   A second worktree, or the same worktree after a branch change, then takes the outputs of
   modules with equal inputs from the cache.
   Trap: the lab build reads `formal/lean4/.lake/build/lib/lean/*.olean` and
   `.lake/build/ir/*.c` as files. With the cache on, Lake can leave an output in the cache
   only. `LAKE_RESTORE_ARTIFACTS=true` (`restoreAllArtifacts`) copies each output into the
   build directory; the lab build needs it.
   Correction after the trial (section 6): "copies" is wrong for Linux on one file system.
   Lake puts a hard link to the cache file in the build directory (a regular file, mode 0444,
   with the time of the module's first build). The lab build reads it as a file; the
   `LAB_SKIP=1` time rule had to change for it (section 6, A4).
2. **Prebuilt outputs from CI.** `lake cache get` and `lake cache put` move cached outputs
   from and to a remote service; `lake pack`, `lake unpack` and `lake upload TAG` move the
   build directory as one archive on a GitHub release. A new container or worktree could take
   the outputs of the formal tree for a core commit, as `tools/fetch-builds.sh` takes the
   binaries. Not set up.
3. **A C compiler cache** (`ccache`). The 43 minutes of C compile have no cache by content.
   `LAB_SKIP=1` covers one tree while file times hold. A new worktree, a `git checkout` that
   changes file times, or a formal-tree change that gives equal C for most modules compiles
   all 708 objects again. Correction after the trial (section 6): the script already had a
   hook, `FOAFNAUT_CC_LAUNCHER`, that puts a launcher such as `ccache` in front of the native
   compiler; ccache was not installed, and with the hook alone a second worktree gets 0 hits
   (the paths differ), so `CCACHE_BASEDIR` is also needed.
   `ccache` gives a hit for each C file whose text, flags and compiler
   are equal, in any worktree.
4. **The lab modules as a Lake library.** The 63 lab modules are compiled by a shell loop:
   no parallel compile (1,344 s serial against a limit of 884 s), no input hashes, no use of
   Lake's cache. As a Lake library they get all three. Open points: the `include_str` files
   (Lake must know them as inputs), the module order that the script also uses for the C
   objects, and the hygiene module.
5. **The slow module.** `SVGRaster` is 638 s of each lab compile that touches it. This is not
   a cache item. Cause (section 6.C2): its 16 `#guard` tests run in the Lean interpreter. The
   change: the tests go into a test program that runs as native code.

## 4. Where a cache must not go

`.github/workflows/verify-lean4.yml` keeps no `.lake` cache on purpose: the hygiene audit
(`tools/lean-hygiene-audit.py --build-log`) reads the `#print axioms` output of the build
log, and a module that is not compiled prints nothing. The Ethereum workflows set
`LAKE_ARTIFACT_CACHE: 'false'`; the workflow files do not give the reason. A cache in the
gate first needs the audit to get its axiom reports from a step that always runs.

So the caches of section 3 are for development builds: agent worktrees, the engine library
for the phone and for Linux measurements. They do not change what the gate proves.

## 5. Order of work

By minutes saved for each build of an agent, and by risk:

1. `ccache` for the C phase of `build-web-render.sh` (item 3; a switch, default on when
   `ccache` is on the path). Check: two builds of one tree give equal objects; the second
   build's C phase time. Changed by the trial: the switch `LAB_CCACHE=1` is off by default
   until one full build has run with it (section 6, B5).
2. Lake's artifact cache for agent worktrees (item 1), with `LAKE_RESTORE_ARTIFACTS=true`.
   Check on a small Lake project with two checkouts, then on one worktree of the real tree:
   the second checkout compiles nothing and the lab build finds its files.
3. A profile of `SVGRaster` and `RenderPlan` (item 5).
4. The lab as a Lake library (item 4): a design step, after 1 to 3.
5. Prebuilt outputs from CI (item 2): needs a job in `danbri/factoidal-builds` and its release
   owner.

A trial of items 1 and 2 started on 2026-12-03; its numbers go into section 6.

State after the trial (2026-12-03): item 2 is in use in agent worktrees (Part A, C1). Item 3 is done
for `SVGRaster` (C2, C3: its checks are a native test program, compile 638 s to 3 s). New items, in
order:

6. The `#guard`s of `WebDocumentTests.lean` (199 s to 299 s of each full build, C5) go into a native
   test program, as in C3.
7. A profile of the `#guard` time of `WebPaint`, `WebRender`, `WebDocument` and `SVG` (C4).
8. The C skip rule of `LAB_SKIP` compares `.trace` times; give it the fingerprint of C6 too.

## 6. Trial results

Cloud machine, 4 cores, 2026-12-03, Lean 4.33.1 (Lake 5.0.0), ccache 4.9.1. Three other agents
ran full builds at the same time (load average 7 to 8.5), so the times below are for a loaded
machine. Every compile of the trial ran at `nice -n 15`, one at a time. Logs and scripts were in
the session's scratch directory (`cache-trial/`), removed at the end.

### Part A: Lake's artifact cache

A1. Two copies of a 3-module project (A; B imports A; C imports B), cache directory set by
`LAKE_CACHE_DIR`:

```
export LAKE_CACHE_DIR=$SCRATCH/lakecache LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
(cd copy1 && lake build -v)   # Built Toy.A, Toy.B, Toy.C, Toy: 7.2 s
(cd copy2 && lake build -v)   # Reused Toy.A, Toy.B, Toy.C, Toy: 2.0 s, no `lean` command run
```

The log of copy 2 has `found artifact in cache` and `restored artifact from cache to
.../copy2/.lake/build/...` for each `.olean`, `.ilean` and `.c`. After a change to B in copy 2,
`lake build -v` gave `Reused Toy.A`, `Built Toy.B`, `Built Toy.C`, `Built Toy`. The files of
copy 1 kept their sha256: a rebuild writes a new file, it does not write into the hard link.

A2. Answers, each by a test on the toy project:

- (a) Yes. A tree built without the cache, then `LAKE_ARTIFACT_CACHE=true lake build` with
  nothing to compile: Lake reports `Replayed` for each module, runs no compile, leaves the
  `.olean` and `.c` files unchanged (same inode, same time), and puts them in the cache
  (16 files for 4 modules). Another copy then built from that cache with 0 compiles.
- (b) `.olean`, `.ilean`, `.c` and, with `lake build Toy:static`, the `.c.o.export` objects
  and the `.a` file are restored as regular files: hard links to the cache file (`stat`: type
  regular file, link count 2 or more, same inode as the cache file), mode `-r--r--r--`. No
  symbolic links (`find -type l`: 0). The restored file keeps the time of the first build of
  that content; the `.trace` and `.hash` files beside it are new.
- (c) No. The key is the content hash of the inputs. Copies at other absolute paths got hits
  (toy copies 1 and 2; and on the real tree, a source worktree, a scratch copy and a second
  scratch copy, three paths).
- (d) `lake cache stage MAPPINGS DIR` copies the artifacts that a mappings file names from the
  cache to a directory; `lake cache unstage DIR` copies them into a cache. The mappings file
  comes from `lake build -o MAPPINGS` with the cache on. They move a cache from one place to
  another (for example from CI to an agent); they do not fill a cache from a build directory
  by themselves. Test: stage from one cache, unstage into an empty one, and a new copy built
  with `Unpacked` for each module and 0 compiles.

A3. The real tree. Source: an idle agent worktree (no file in its `formal/lean4/.lake` newer
than 60 minutes; branch `wip/layers-stage1-host`). Its `formal/lean4` sources (67 MB, no
`.lake`), `third_party/hacl` and `tools/wasmvm/quickjs` (the lakefile reads both through
`../..`) were copied into two scratch trees `b` and `f`, and its `.lake` (1.6 GB) into `b`
(`diff -rq` of the sources: equal). The targets were the four `lake build` lists of
`build-web-render.sh --native` (90 targets).

```
(cd b/formal/lean4 && lake build --no-build TARGETS)        # All targets up-to-date (1094 jobs), 1.6 s
(cd b/formal/lean4 && LAKE_CACHE_DIR=C LAKE_ARTIFACT_CACHE=true lake build -v TARGETS)
    # 0 Built, 1085 Replayed, 4.5 s; cache 1,612 MB apparent size, 3,472 files
(cd f/formal/lean4 && LAKE_CACHE_DIR=C LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true \
    lake build -v TARGETS)
    # 0 Built, 1085 Reused, 10 Ran (6 static libraries, 2 input files, 2 Lake jobs), 25.1 s
```

- `f` (no `.lake` before) got `.lake` of 1,627 MB apparent size. Disk use counted by inode
  (`du` of `b`, then the cache, then `f`): 1,636 MB, then +5 MB, then +20 MB. A second worktree
  costs about 20 MB of disk instead of 1.6 GB, while the cache and the worktrees are on one
  file system.
- 20 files (10 `.olean`, 10 `.c` from `.lake/build/ir`): sha256 equal to the source worktree,
  20 of 20; all regular files with link count 3, mode `-r--r--r--`; 0 symbolic links.
  `bin/bubblepop-realm` (42 MB) and the `lib/*.a` files were restored too.
- The build log of `f` has 0 `depends on axioms` lines and 0 warnings; the log of `b`
  (`Replayed`) has 408 and 145. This confirms section 4: a restored module prints nothing, so
  the CI gate must not use the cache.
- Not measured: a lab build in `f`. The lab build's Lean phase reads only these files, which
  are present and equal by sha256; the whole lab build was not run (rule of this trial: no lab
  build while the build agents run).

A4. A defect that the cache would cause, fixed in the same commit: the `LAB_SKIP=1` rules of
`build-web-render.sh` compare file times. A restored `.olean` or `.c` keeps the time of its
first build (in `f`: `Scene.olean` 2026-12-02 20:44, restored 2026-12-03 20:55). After a branch
change that restores other content with an older time, the lab modules and the `Core_*` objects
would not be compiled again. The rules now also compare with the module's `.trace` file, which
Lake writes when it builds or restores the module and leaves unchanged when the module is up
to date (toy test: `.trace` time unchanged by a no-op `lake build`, with and without the cache).
Not checked by a full lab build.

A5. `tools/lean-shared-cache.sh` prints the three settings for `eval`; default directory
`$HOME/.cache/factoidal-lake`. Its header says what it does not do and that
`verify-lean4.yml` must not use it.

### Part B: ccache for the C phase

B1. `apt-get install -y ccache` installed ccache 4.9.1.

B2. The native (Linux, no LTO) compile line for a lab object and for a `Core_L4Factoidal_*`
object is the same, run from `formal/lean4` (`cd "$PROJECT"`), `COMPILE_JOBS` (4) at a time:

```
leanc -O3 -DNDEBUG -include $LAB/lean_no_heartbeat.h -Dlean_inc_heartbeat=foafnaut_no_heartbeat \
  -c $LAB/.build/web-render/ir/SVGPath.c -o $LAB/.build/web-render/obj-native/SVGPath.o
leanc ... -c $PROJECT/.lake/build/ir/L4Factoidal/Rendering/Woff.c \
  -o $LAB/.build/web-render/obj-native/Core_L4Factoidal_Rendering_Woff.o
```

`leanc --print-cflags` adds `-fPIC -fvisibility=hidden -ffp-contract=off` and others, and no
`-g`. `leanc` is an ELF program that runs the toolchain's clang; ccache accepts it as the
compiler (12 of 12 calls cacheable).

B3. Sample: 12 C files from an agent's last build, 2.6 MB in all: 6 lab files (`SVGPath`,
`ImagePNG`, `WebGesture`, `WebHistory`, `ImageGIF`, `SVGStroke`) and 6 formal-tree files
(`Rendering/Woff`, `SfntNormalize`, `Grid/Align`, `Animation/Effect`, `Observe`,
`BoxTransform`). `Style.c` (10.0 MB) was left out without a test: `Layout.c` (5.6 MB) took more
than 13 minutes on this machine (section 1), more than the 10-minute limit of the trial. Each
file compiled one at a time at `nice -n 15`, with the flags of B2:

- (i) plain: 18.03 s in all (0.52 s to 3.74 s for each file).
- (ii) ccache, empty cache: 20.01 s; 12 misses. A second empty-cache run: 17.36 s. The cost of
  a miss is inside the noise of the loaded machine.
- (iii) ccache again, same directory: 0.48 s; 12 hits (direct), 0 misses. The 12 objects of
  (i) and (iii) have equal sha256 (12 of 12).
- (iv) ccache, a copy of the files at another directory path (as another worktree): 19.53 s,
  0 hits, 12 misses. Setting that gives hits: `CCACHE_BASEDIR` set to the root of each copy,
  and the compile run from inside it (as the script runs from `formal/lean4`): 0.34 s, 12 hits,
  0 misses; objects equal by sha256 to (i), 12 of 12. No `-fdebug-prefix-map` or `hash_dir`
  change is needed, because the flags have no `-g`.
- Cache size for the 12 objects: 8.5 MB (`du`), for 1.8 MB of objects.

Estimate, not a measurement: if all 708 objects hit, the C phase is about 708 x 0.03 s, under
1 minute, against 2,587 s in section 1. A change in the formal tree changes the C of the
changed modules and of the modules whose code inlines from them; those miss.

B4. `build-web-render.sh`, switch `LAB_CCACHE=1` (off by default): `ccache` goes in front of
each native C compile, `CCACHE_BASEDIR=$ROOT`, and `CCACHE_STATSLOG` is a log of this run only;
after the native C phase one line prints `LAB_CCACHE: native C compiles: H hits, M misses`.
With `LAB_CCACHE=1` and no `ccache` on PATH, or with `FOAFNAUT_CC_LAUNCHER` also set, the build
stops with a message. With the switch off, no compile command line changed (the diff touches no
`compile_bg` line); `bash -n` passes. Wasm compiles are not changed.

B5. Not checked: a full build with `LAB_CCACHE=1` (it needs a build slot). The coordinator asks
one of the build agents to pass `LAB_CCACHE=1` on its next full build, and a second worktree to
build after it; the numbers to record are the `LAB_CCACHE:` line and the C phase time of each.

### C1: two builds that write the cache at the same time

Result: safe as far as this test and the Lake source show. Two builds that write one cache at
the same time gave correct outputs and a correct cache in 5 of 5 rounds. Lake puts each module
artifact into the cache with one hard link of the finished file, so no reader can see a part of
a file.

Test. A generated Lake project of 20 modules plus a root module. Each module imports the
module before it and the module 5 before it. Every third module has a `decide +kernel` proof
and a literal array of 400 numbers, so it takes 1.1 to 1.7 s to compile. A build with no cache
took 17.4 s; it is the reference. In each round, with a new empty cache:

```
export LAKE_CACHE_DIR=$ROUND/cache LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
(cd a && lake build -v > a.log 2>&1) &  (cd b && lake build -v > b.log 2>&1) &  wait
(cd c && lake build -v)    # third copy, after the round
```

- Exit codes: 0 and 0 in all 5 rounds.
- Overlap: copy a compiled 19 to 21 of 21 modules, copy b 18 to 20, in each round. So both
  builds compiled most modules and wrote them to the cache at about the same time.
- Outputs: all 42 `.olean` and `.c` files of each copy had the same sha256 as the reference,
  in each round (0 differences in 10 trees).
- Cache: 84 files in each round (21 x `.olean`, `.ilean`, `.c`, and 21 output mappings). There
  were no files of size 0, and every artifact name has the hash form (no temporary or partial
  file).
- Third copy: exit 0, 0 modules compiled, 21 reused, 42 of 42 files equal to the reference, in
  each round.
- No `invalid JSON`, `have issues` or `failed to cache` message in any log.

Lake source (4.33.1):

- `Cache.saveArtifact` in `Lake/Build/Common.lean`. This function puts a binary artifact into
  the cache (all module outputs are binary: `Lake/Build/Module.lean` calls `cacheArtifact`
  with `text := false`). If the cache file does not exist, it calls
  `IO.FS.hardLink file cacheFile`. The local file is complete when this happens, so the
  link is atomic. If a second build makes the link first, the error is `alreadyExists`, and
  Lake ignores it.
- Not atomic, case 1: when the hard link fails for another cause (for example a cache on
  another file system), Lake calls `writeBinFileIfNew` (`Lake/Util/IO.lean`). That function
  creates the file with `writeNew` (exclusive create) and then writes the data. A second build
  can see the file before its data is written. Our cache and our worktrees are on one file
  system, so this case does not occur. Keep `LAKE_CACHE_DIR` on the file system of the
  worktrees.
- Not atomic, case 2: the input-to-output mapping (`outputs/<scope>/<hash>.json`) is written
  by `writeOutputsCore` (`Lake/Config/Cache.lean`) with `IO.FS.writeFile` (truncate, then
  write). A build that reads a part of the file gets `invalid JSON` from `readOutputs?`, then a
  warning, and it compiles the module again. The result is a lost cache hit, not a wrong
  output. When both builds write, they write the same content.
- No check: 5 rounds on 4 cores cannot show that no race exists. They show that the common
  case (two builds of equal sources at the same time) is correct.

### C2: where the compile time of SVGRaster and RenderPlan goes

Result: 843 s of the 847 s compile of `SVGRaster` is `#guard` tests that the Lean interpreter
runs while the file compiles. `RenderPlan` compiled in 2.1 s, so this trial did not reproduce
its 310 s in section 1.

Method. `free -g` gave 13 GB available. Sources and `.olean` files came from the idle agent
worktree of A3, read only. Its `SVGRaster.lean`, `RenderPlan.lean` and `SVG.lean` differ from
`main` (29, 104 and 38 changed lines). The other 43 files of the import closure are equal. So I
compiled that worktree's own two files against its own build, which is consistent. Its
`RenderPlan.lean` is byte-equal to the file at commit 2296c1e57, the commit of section 1.

```
LEAN_PATH=$W/labs/demos/foafnaut/.build/web-render/olean:$W/formal/lean4/.lake/build/lib/lean \
LEAN_NUM_THREADS=1 nice -n 15 timeout 3000 /usr/bin/time -v \
  lean -R $SCRATCH/lab -Dprofiler=true -Dprofiler.threshold=200 $SCRATCH/lab/SVGRaster.lean -o $SCRATCH/SVGRaster.olean
```

SVGRaster: 847 s wall, 677 s user CPU, peak resident memory 730 MB. The machine had a load
of 7 to 8 from other builds. Cumulative profile, the largest entries:

- interpretation: 843 s
- elaboration: 0.97 s
- typeclass inference: 0.63 s
- import: 0.50 s
- type checking: 0.44 s
- code generation (LCNF base 0.33 s, mono 0.17 s, impure 0.09 s, IR 0.02 s): 0.61 s in all
- tactic execution: 0.28 s
- simp: 0.17 s
- `.olean` serialization: 0.13 s

Everything else was less than 0.12 s each. There was no `decide`, `omega` or instance search
entry above the threshold.

The slowest declarations. Only 9 went above the 200 ms threshold, and all 9 are the
interpreter that runs a `#guard`. The profiler names each one by a generated name
(`_private.SVGRaster.0._tmp._@.SVGRaster.<n>._hygCtx._hyg.<k>`), not by a line. In the order
that they ran, the times were: 170 s, 91.9 s, 1.05 s, 2.14 s, 8.09 s, 65.5 s, 336 s, 62.6 s,
105 s. The file has 16 `#guard` commands, at lines 607 to 692 (627 to 692 compare
`rasterSpec`, `rasterAll`, `rasterTiles` and `rasterFast` on whole scenes). Each guard runs
after the one before it, so this order is the source order of the 9 guards above the
threshold. The profile does not say which line each one is.

Cause. `#guard` evaluates its expression in the interpreter of the `lean` process.
`build-web-render.sh` compiles the lab modules with plain `lean -o -c`, with no shared
library and no `precompileModules`. So the raster code of this module and of the lab modules
that it imports (`SVG` and the rest) runs as interpreted IR, pixel by pixel, on the test
scenes. The evidence: interpretation is 99.5% of the wall time. Elaboration, type checking
and code generation together are less than 3 s.

RenderPlan: 2.1 s wall, 1.5 s user CPU. The largest entries were elaboration 0.79 s and
`import` 0.39 s; interpretation was 0.02 s, for its 11 `#guard` lines. The 310 s of section 1
is not the compile of this file. Section 1 does not say how it measured the time of each
module. A time taken between two `LEAN <module>` lines of the build log would include other
work. Not explained by this trial.

A cheap change (described, not made). Move the differential `#guard` tests of `SVGRaster`
(lines 607 to 692, with their scene helpers) out of the engine's import path. They can go into
a test module that the build compiles to native code and runs as a program, or into a step
that runs only in the test suite. Expected saving: about 840 s of CPU in each lab build that
compiles `SVGRaster` (on this loaded machine); the module itself then compiles in about 4 s.
The tests still have to run. As native code they would take much less time than in the
interpreter, but this trial did not measure how much. A second option is smaller scenes in the
guards; the saving depends on the size.

### C3: the SVGRaster checks as a native test program

Result: `SVGRaster` compiles in 3 s, against 638 to 854 s before. Its 16 checks run as native code
in 36.5 s and pass: 16 pass, 0 fail (out of 16). Branch `wip/1390-svgraster-guards`.

What changed. The 16 `#guard` lines of `SVGRaster.lean`, with their five scenes, are now
`SVGRasterChecks.lean`: one named check for each, with the same expression and the same expected
value. No check stayed as a `#guard`; the 7 checks that took less than 200 ms in the interpreter
(C2) also take less than 25 ms as native code, and one list keeps them together.
`build-web-render.sh --native` compiles the file to C after the test files, compiles it with the
engine's flags, links it with the engine's objects (its own `main` in place of `WebRenderCLI`'s,
4 s for the compile and the link), and runs it after the native link. A failed check stops the
build (exit code read, message `SVGRasterChecks failed`). `--wasm` and `--source-only` have no
native link: they run the file with `lean --run` (interpreter), at the old cost. The file sets
`compiler.extract_closed false`; without it the compiler could make each check a constant that is
computed when the program starts, and the time of each check would read 0. Hygiene: no
`partial def`, no `extern`, no `sorry`, no `native_decide`.

Measured (cloud machine, 4 cores, load 7 to 10 from other builds, Lake cache on, no ccache):

| | Before | After | Source |
|---|---|---|---|
| `SVGRaster` compile | 638 s (19:27:22 to 19:38:00) | 3 s (22:12:12 to 22:12:15) | build logs, time between `LEAN` lines |
| Same, two other builds of the day | 676 s, 854 s | | logs of 17:33 and 20:09 |
| Lab module pass (`LEAN Graphics` to `LEAN LabHygiene`) | 1,029 s | 379 s | same logs |
| `SVGRasterChecks`, native | (843 s in the interpreter, C2) | 36.5 s | its own lines; slowest: `rasterSpec = rasterAll` on the guard scene, 14.0 s |
| Full build, slot to `WEB_RENDER_BUILD_RC` | 4,008 s (commit 2296c1e57, `lab-build-b8`) | 4,164 s | the C phase was 43 min and 48 min |

The full build did not get shorter on this machine: the C phase (no ccache, 708 objects, load 7 to
10) varied by more than the 650 s that the Lean pass saved. With ccache warm (B4) or `LAB_SKIP=1`,
the Lean pass is most of a build, and there the saving is the 635 to 850 s of `SVGRaster`.

Before: log `lab-build-b8.log` (2296c1e57). After: log of commit 8e8b38be1 (`build-full.log` in the
session scratch). Each number is the time between two log lines.

### C4: `#guard` time of the other slow modules

Not measured. The four modules have `#guard` lines and no `#eval`: `WebPaint` 24, `WebRender` 30,
`WebDocument` 48, `SVG` 34 (counted with `grep`). A profile of each module with
`-Dprofiler=true` against a built tree was not run: the build slots were in use by the builds of
C6, and a profile run outside a slot would compete with them. Command for the next session, from a
tree whose lab build is complete, through `tools/buildslot.sh`:
`LEAN_NUM_THREADS=1 LEAN_PATH=<lab olean dir>:formal/lean4/.lake/build/lib/lean lean -Dprofiler=true
-Dprofiler.threshold=200 labs/demos/foafnaut/WebPaint.lean`. The rule of C3 applies where one module
has more than 20 s of `#guard` time.

### C5: the 310 s with no log line

Result: the 310 s of section 1 is the test step: 17 Lean test files that the script compiles with
no output after the second pass of the lab modules, so the interpreter runs their `#guard`s.
`WebDocumentTests.lean` is most of it.

Method. The script between the last `LEAN RenderPlan ... (with hygiene counts)` line and the
first `NATIVE` line runs: the 17 test files (`lean -R "$LAB" "$LAB/X.lean"`, no `-o`), then
`lean -c` of `WebRenderCLI`, then a Python walk of the import closure (less than 1 s). None of them
printed a line. Each step now prints `TEST <file> <time>` or `LEAN WebRenderCLI <time>`. Two
measurements:

- Each command alone, against the built tree of an idle worktree (load 6 to 7): 253 s in all;
  `WebDocumentTests` 199.7 s, `WebRenderFontRequestsTests` 17.0 s, `WebRenderCLI` 9.0 s, every other
  file less than 7 s.
- In the full build of C3 (load 7 to 10): 349 s for the test files; `WebDocumentTests` 299 s,
  `WebRenderFontRequestsTests` 19 s, `ImageTests` 5 s, the others 1 to 4 s; `WebRenderCLI` 8 s.

Must it run on every build? The test files are tests, so they run in a full build. An up-to-date
check cannot skip them today: `WebDocumentTests` imports `WebDocument`, which is after `WebBuild`
in `LAB_MODULES`, and the script compiles `WebBuild` and every module after it again in each run
(the build facts and the hygiene counts are new each time). So the inputs of the slow file are new
in each build. What makes it shorter:

1. `LAB_TESTS=0` (this branch) skips all test steps for a build whose commit a full build has
   tested: 349 s and the 37 s of `SVGRasterChecks` in the build of C3.
2. The slow `#guard`s of `WebDocumentTests.lean` go into a native test program, as in C3. Not done:
   its guards were not profiled one by one.

### C6: the first build with the cache settings in a tree built without them

Finding (coordinator, 2026-12-03, from the compositor agent's build): 1,568 s at priority 1, load
4 to 10. Lake compiled 0 modules and replayed 166; ccache had 87 hits and 22 misses; `LAB_SKIP` did
not compile 602 C objects again; but every lab module was compiled again (`LAB_SKIP: 0`).

What the tree shows (worktree `agent-a988b0b1f2effe64d`, read only). At 21:37:56 Lake wrote the
`.trace` and `.olean.hash` files of 14 formal modules (`JS/Modules`, `JS/Snapshot`, the
`WasmVM/Hosts/LeanJS*`, `Page`, `PageAot`, `PageEvents` modules, three `WasmVM/Tests/LeanJS*`
modules, `Rendering/Animation/Api`). Each of these `.trace` files is `"synthetic": true` with no
inputs, and each `.olean` is a hard link (5 links, mode 0444, time 16:44:26) to a cache file that
another worktree had made. The merge just before (at 21:37) changed no file under `formal/lean4` or
`tools/wasmvm`. `lab_module_current` compared `.trace` times, so every lab module was older than a
formal `.trace` and was compiled again. Whether the 14 `.olean` files changed their bytes is not
known: the files of the earlier build were replaced.

Reproduction on small trees (Lean 4.33.1, Lake 5.0.0; scripts `c6/run.sh`, `run2.sh`, `run3.sh` in
the session scratch). Three cases, each `lake build` without the variables, then with them:
one library; a library that `needs` a text `input_file` (as `LeanJSHost` needs `prelude.js`) and a
module of another library that imports it; and the second tree with the cache first filled by a
copy of the tree at another path. In all three, the first build with the variables wrote no
`.trace` and no `.olean` again: `.olean` bytes, times and `.trace` text were equal; only the
`.hash` files got a new time (first case) or the `.olean` files a second hard link (cache entry). So
the real case is not reproduced; its trigger is not known. The cost is real all the same.

Fix (branch `wip/1390-svgraster-guards`, commit 834c2387e). `formal-fingerprint.py` gives the
SHA-256 of the sorted lines `<path> <content hash>` of the formal tree's `.olean` files, from the
`.olean.hash` files that Lake writes (the same values as in the `.trace` outputs). The build records
it after each complete pass of the lab modules (`formal-fingerprint.txt`). At the next
`LAB_SKIP=1` run, when it is equal, `lab_module_current` does not read formal file times; when it
differs, is not recorded, or a `.hash` is missing (`none`), the time rule decides as before. So a
formal `.olean` whose bytes changed still compiles every lab module after it. Test:
`tools/test_lab_formal_fingerprint.sh` (a Lake project; 5 pass, 0 fail (out of 5)): new `.trace`
and `.hash` times with equal bytes keep the fingerprint (the old rule would compile again: 3 newer
`.trace` files); a changed source changes the fingerprint; a missing `.hash` gives `none`. The C
skip rule still compares `.trace` times, so the 14 modules' C files are compiled again (ccache hits
when it is on). One-time cost: a tree's first build with this script has no recorded fingerprint,
so it uses the time rule once.

A second trigger, found in this trial and reproducible. `build-web-render.sh --native` ran
`lake build` of `HTTP.ClientH1` and `HTTP.ClientH1Wire` after the lab pass. In the full build of
C3, Lake restored the two from the shared cache at 22:17:09, with synthetic `.trace` files newer
than every lab `.olean`. The next `LAB_SKIP=1` run (A below, time rule, no fingerprint recorded
yet) compiled all lab modules again. Fix (commit 645a13c3e): that `lake build` runs before the
lab pass.

Two builds after the full build of C3 (load 8.5 to 9.6, Lake cache on, no ccache):

| Build | Settings and state | Lab modules compiled | C objects not compiled again | Time |
|---|---|---|---|---|
| A | `LAB_SKIP=1`, no source change; no fingerprint recorded; the two HTTP `.trace` files newer | all 60 (418 s) | 625 | 979 s |
| B | `LAB_SKIP=1 LAB_TESTS=0`; the `.trace` and `.olean.hash` files of the 14 modules of the finding written again (new time, same text) | 6 (`WebBuild` and after, compiled in each run), 54 skipped | 669 | 277 s |
| E | `LAB_SKIP=1`, tests on; after the merge of `origin/main` e2544518b (formal and lab sources changed: fingerprint changed, time rule) | all 62 (347 s) | 605 | 1,147 s |
| F | `LAB_SKIP=1`, tests on; no change after E (fingerprint equal) | 6, 56 skipped (about 120 s) | 682 | 575 s |

B is the case of the finding: the fingerprint was equal, so the 14 newer `.trace` files did not
compile the lab modules. With the old rule, B would have compiled all 60 (A shows the cost).

E and F (2026-12-04, load 4.7 to 10.2, branch head d6829b249 with the build-web-render.sh of
fa34d7803): both `WEB_RENDER_BUILD_RC=0`, `SVGRasterChecks` 16 pass, 0 fail (out of 16). In F the
test files took 269 s (`WebDocumentTests` 218 s) and the checks run and link about 60 s, so
F with `LAB_TESTS=0` would be about 250 s, near B. E was the check build of the merged tree.

`LAB_TESTS=0`, from A: the 17 test files took 223 s (23:22:01 to 23:25:44) and `SVGRasterChecks`
37 s to run plus its compile and link; B ran none of them.

A build that does not end (container restart of 2026-12-03, about 23:39 UTC; a kill; a Lean error).
What `LAB_SKIP=1` does with files that a stopped build can leave truncated, from the code and one
`strace` of `lean -o X.olean -c X.c X.lean` (Lean 4.33.1):

- Lab `.olean`: Lean writes `X.olean.tmp.<pid>` and renames it, so an `.olean` is complete or old.
- Lab `.c`: Lean writes it in place, after the `.olean`. A kill in that write left a new complete
  `.olean` and a truncated `.c` that the time rule took as current (non-empty, newer than the
  source). Fix (this branch): the script writes the module name to `lab-compiling.txt` before each
  lab compile and removes the file when the compile ends with success. When the file is present at
  the next run, that module and every module after it compile again. An empty `.olean` or `.c` was
  already compiled again (`-s`). Test: `tools/test_lab_skip_rule.sh` reads `lab_module_current` from
  the script and runs it on a file fixture: 7 pass, 0 fail (out of 7).
- Fingerprint: `formal-fingerprint.txt` is removed before the lab pass and written after it, so a
  stopped pass leaves no record and the next run uses the time rule. The fingerprint is computed after
  the script's `lake build`, so it describes a formal tree that Lake took as up to date.
- C objects: `obj-native/flags.txt` is removed before the C phase and written after all compiles
  passed, so a stopped C phase compiles every object again at the next run.
- Not covered: a formal `.c` that a stopped Lake compile left truncated, with a `.trace` that Lake
  takes as current. The C skip rule then compiles it again (the `.c` is newer than its object) and the
  compile fails with an error; it does not give a wrong engine.

The phone build chain on the Mac (read from `tools/ios/phone_lib.py` and `build_device_lib.py`).
`phone.sh source` runs a copy of `build-web-render.sh` in the phone tree with `LAB_SKIP=1
--source-only`, so the lab skip rule, the fingerprint and `lab-compiling.txt` apply there. It now also
passes `LAB_TESTS=0`: the copy removed the test lines by text match, and the test steps of this
branch broke that match (`tools/ios/test_phone.py` found it; fixed, 78 pass, 0 fail (out of 78)). It
does not run `tools/lean-shared-cache.sh`, so the Lake cache is on only when the caller sets it.
`build_device_lib.py` compiles the iOS C with its own rule: an object is current when it is not older
than its `.c` and the stamp of its compile command is equal; stamps are written after a compile
succeeds. It does not read the fingerprint, and it uses no ccache.

### Recommendation for agent worktrees

Settings for every agent lab build from 2026-12-03 (branch `wip/1390-svgraster-guards` and later):

```
eval "$(tools/lean-shared-cache.sh)"
LAB_SKIP=1 tools/buildslot.sh -p 2 bash labs/demos/foafnaut/build-web-render.sh --native
```

Add `LAB_TESTS=0` only for a commit whose tests a full build has already run. Do not turn the
settings on and off in one tree: each change of settings can cost a build that compiles all lab
modules again.

One-time cost. The first `LAB_SKIP=1` build in a tree with no recorded fingerprint
(`formal-fingerprint.txt`), and the first build after the tree changes settings (Lake cache on or
off), use the time rule once and can compile all 60 lab modules: 979 s measured (A of C6), 1,568 s
in the finding of C6. Turn the settings on at a point where one full lab build is acceptable. After
that build, a build with no change to formal sources skips the lab modules before `WebBuild` (B of
C6: 277 s with `LAB_TESTS=0`).

- Lake cache: `eval "$(tools/lean-shared-cache.sh)"` before `lake build` in every agent
  worktree (not in CI). The first agent that runs a build with it fills the cache; a tree
  already built fills it in seconds with no compile.
- ccache: `LAB_CCACHE=1` for agent builds once B5 has passed; it stays off by default in the
  script until then.

## Completed-build export, 6 December

The [native startup/build worknote](../20261206-native-startup-and-incremental-builds.md#remote-handoff-using-the-existing-builder)
records the next cache boundary. The existing renderer builder can write an
optional receipt of the Lake targets it actually built. A separate exporter
binds that receipt to the native engine's source witness, commit and compiler
versions, then uses pinned Lake's `--no-build` mappings output and official
`lake cache stage` layout. A required compilation fails export; the exporter
never falls back to a cold build. The recipient uses `lake cache unstage` and
the existing shared-cache helper.

There is no second module inventory or cache database. The current 91 requests
include the realm executable and existing realm module roots, without adding
new static-library targets. Lab modules and native renderer C objects remain
outside this archive. Fresh axiom/hygiene checks remain separate from restored
development artifacts. The companion builds workflow uploads this optional
seven-day cache product only after the native worker artifact is preserved;
older source revisions skip the capability. The small real-Lake transfer check
and full-browser/hosted qualification are distinct results in the worknote.
