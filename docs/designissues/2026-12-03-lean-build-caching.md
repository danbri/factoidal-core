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

- Two lab modules are 70% of the Lean time: `SVGRaster` 638 s and `RenderPlan` 310 s. Then
  `WebPaint` 98 s, `WebRender` 51 s, `WebDocument` 51 s, `SVG` 32 s, `WebShell` 28 s.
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
2. **Prebuilt outputs from CI.** `lake cache get` and `lake cache put` move cached outputs
   from and to a remote service; `lake pack`, `lake unpack` and `lake upload TAG` move the
   build directory as one archive on a GitHub release. A new container or worktree could take
   the outputs of the formal tree for a core commit, as `tools/fetch-builds.sh` takes the
   binaries. Not set up.
3. **A C compiler cache** (`ccache`). The 43 minutes of C compile have no cache by content.
   `LAB_SKIP=1` covers one tree while file times hold. A new worktree, a `git checkout` that
   changes file times, or a formal-tree change that gives equal C for most modules compiles
   all 708 objects again. `ccache` gives a hit for each C file whose text, flags and compiler
   are equal, in any worktree.
4. **The lab modules as a Lake library.** The 63 lab modules are compiled by a shell loop:
   no parallel compile (1,344 s serial against a limit of 884 s), no input hashes, no use of
   Lake's cache. As a Lake library they get all three. Open points: the `include_str` files
   (Lake must know them as inputs), the module order that the script also uses for the C
   objects, and the hygiene module.
5. **The two slow modules.** `SVGRaster` and `RenderPlan` are 948 s of each lab compile that
   touches them. This is not a cache item. A profile of their compile (`lean --profile`) is
   the first step; the cause is not known.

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
   build's C phase time.
2. Lake's artifact cache for agent worktrees (item 1), with `LAKE_RESTORE_ARTIFACTS=true`.
   Check on a small Lake project with two checkouts, then on one worktree of the real tree:
   the second checkout compiles nothing and the lab build finds its files.
3. A profile of `SVGRaster` and `RenderPlan` (item 5).
4. The lab as a Lake library (item 4): a design step, after 1 to 3.
5. Prebuilt outputs from CI (item 2): needs a job in `danbri/factoidal-builds` and its release
   owner.

A trial of items 1 and 2 started on 2026-12-03; its numbers go into section 6.

## 6. Trial results

Not measured yet.
