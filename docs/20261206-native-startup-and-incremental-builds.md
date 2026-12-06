# Native startup and incremental builds — 6 December 2026

Continuation of [native browser reconciliation](https://github.com/danbri/factoidal-core/pull/1437),
starting at `8515931df762b4588fff2ba6f24e8c23cbc1675a`.
The startup model was recorded before implementation in
[issue 1454](https://github.com/danbri/factoidal-core/issues/1454).
Build optimisation continues under [issue 1390](https://github.com/danbri/factoidal-core/issues/1390).

## Release direction

The existing [48-item ex-Deno acceptance matrix](20261201-foafnaut-parity-acceptance.md)
remains the browser release checklist. The source inventory in
[the native UX audit](20261205-native-ux-coverage-audit.md) distinguishes implemented
code from installed-package acceptance. Compile checks alone do not close those rows.

The integration order is:

1. Preserve the common renderer, loading, Settings and input work in PR 1437.
2. Make loaded-document startup, completed-turn observation and first-frame input
   common to desktop and UIKit, consuming the existing Lean decisions.
3. Connect the remaining ex-Deno browser UI and behaviour to the native hosts and
   replay the existing acceptance fixtures in the packages.
4. Build, test and identify the exact Linux/macOS packages; exercise the signed
   iPhone/iPad app separately. Android currently has shared-crate compiler evidence,
   not application acceptance.

Navigation, runtime admission, UI state and browser words belong in Lean. Rust
holds the ABI, byte transport, OS events and presentation receipts. Reuse the
existing `DocumentInputs`, runtime preferences and session identities rather than
adding another document/resource store.

The frozen 0.42.0 ident/demo candidate in
[issue 1406](https://github.com/danbri/factoidal-core/issues/1406) has separate release
coordination. Its successful historical build did not run the native package/window
jobs and is not acceptance of this native-browser integration.

## Lean owns the startup count

`WebDocument.inspectIn` now emits `startupScripts` from the same script descriptors,
module count and enabled handler flag already emitted by inspection. There is no
additional DOM traversal. `List.countP` counts the non-data descriptors without
allocating a filtered list. Desktop's inspection decoder requires the unsigned
aggregate; a mismatched engine missing it is refused. The Rust recount is removed.

| Declaration | Statement | Checked axiom report |
| --- | --- | --- |
| `WebDocument.startupScriptCount_eq_zero_iff` | Zero exactly when the executable descriptor list is empty, modules are zero and handlers are disabled | `propext`, `Classical.choice`, `Quot.sound` |
| `WebDocument.startupScriptCount_pos_of_modules` | A positive module count implies a positive startup count | `propext`, `Quot.sound` |
| `WebDocument.startupScriptCount_pos_of_handlers` | Enabled handlers imply a positive startup count | `propext` |
| `WebDocument.startupScriptCount_of_data_only` | Data-only descriptors with no modules or handlers contribute zero | `propext`, `Classical.choice`, `Quot.sound` |

These statements concern the executable inspection aggregate. They do not prove
HTML conformance, script execution, FFI transport or device behaviour. Both the
initial isolated check and the subsequent compilation of `WebDocument.lean` in the
native engine build passed under Lean 4.33.1 with these axiom sets.

The inspection guards cover static, data-only, classic, module-only, handler-only,
mixed and explicitly skipped sources. The mixed page has two handlers but retains
the existing single handler contribution. The native transport test rejects a
missing count and accepts the authoritative count even when legacy component
fields disagree. Two existing runtime Settings tests now inspect the field directly.

This is the first part of issue 1454. UIKit's eager demo startup, the desktop's
fixed-fixture/empty-tab shortcuts, and the compositor test adapter's descriptor
recount still need the subsequent shared-lifecycle work. No claim is made that
this change alone connects UIKit to that lifecycle.

## Less repeated compilation, with current hygiene evidence

The renderer script formerly compiled `WebBuild`, `WebAbout`, `WebHostContract`,
`WebDocument`, `WebSession` and `RenderPlan` twice on every build: once before
collecting hygiene counts and once after embedding them.

It now uses the previous valid counts provisionally in the first pass, while
generating the current version, full commit, UTC build time, dirty state and
release state. It always runs the current Lean hygiene checks. The complete build
record generated from those fresh counts is compared byte for byte with the
provisional record. Equal records need no second compilation. Changed, missing or
malformed previous counts retain the two-pass route. Missing or malformed fresh
counts refuse the build. An interrupted pass cannot publish old hygiene evidence
as a current result.

`WebBuild` still compiles on each invocation to embed its current identity. This
change does not replace the existing incremental cache, omit tests, or alter the
reported build time. It removes a duplicate pass when the fresh result permits it.

The full-corpus CI audit now explicitly sets `use-github-cache: false`,
`use-mathlib-cache: false` and `LAKE_ARTIFACT_CACHE: 'false'`. The upstream Lean
action otherwise enables its `.lake` cache independently of `auto-config`.
This makes the workflow match its stated fresh-compilation contract. Ordinary
saved Lake traces can replay their logs, whereas artifact-only restoration may
have no compilation log; the configuration mismatch does not establish that
historical checks missed a particular proof.

## Linux binary checking

The Linux link branch cleared `LIBRARY` to avoid entering the macOS link branch.
The final binary check also required that variable, so Linux skipped the scan for
Lean compiler modules and the size report. The link branches are now an explicit
Linux/Darwin pair, preserving the produced library path for the existing checker.

Two regression controls exercise the real checker through the Linux shell entry
point with small ELF libraries. A clean fixture must report its actual byte size;
a fixture exporting `initialize_Lean_Elab_BudgetFixture` must fail before a source
witness is written. Both controls fail against the earlier script and pass with
the fix. Unrelated compiler/engine steps in this fixture are stubs, not engine
validation.

Linux had no recorded size reference. Its new `linux-x86_64` reference is the
verified main-branch library from core `73ff37dea4a803b937bdfbfb84ea6f49ad49c8d3`,
[builds run 47630491276](https://github.com/danbri/factoidal-builds/actions/runs/47630491276),
artifact `15979504028`, SHA-256
`d3901b220706b6df0e0639adfc84c1ea35724eb5aab76ecc692414cd777ba303`.
This establishes a reference of **84,855,760 bytes**, with the existing 2% rule
giving a ceiling of **86,552,875 bytes**. Existing platform references were not
raised. The candidate library is **84,960,480 bytes**: +104,720 bytes (+0.1234%)
against main and 1,592,395 bytes below the ceiling. This comparison includes the
parent reconciliation branch, not just the startup-count change. The actual
candidate also passes the compiler-symbol scan.

## Lake conventions for development

Use the existing helper from the explicit Lean project directory:

```bash
cd formal/lean4
eval "$(../../tools/lean-shared-cache.sh)"
lake build +L4Factoidal.Rendering.Layout
```

The helper enables `LAKE_ARTIFACT_CACHE` and `LAKE_RESTORE_ARTIFACTS`, with one
shared `LAKE_CACHE_DIR`. Keep cache and worktrees on the same filesystem when
possible so Lake can hard-link restored outputs. Do not share a mutable build
directory between independently edited worktrees or edit cached outputs in place.
Use `FACTOIDAL_LAKE_CACHE` to select an appropriate disk-backed location when the
home directory is a memory filesystem.

For a registered formal module, prefer a focused `lake build +Module` while
editing. `lake lean path/to/File.lean` rebuilds its imports before checking the
file; `lake env lean` uses already-built imports. The browser lab's top-level
modules are not yet registered in Lake, so those commands do not by themselves
replace its current ordered lab build.

Cold machines can use Lake's existing artifact format:

```bash
lake build <targets> -o /tmp/factoidal-outputs.jsonl
lake cache stage /tmp/factoidal-outputs.jsonl /tmp/factoidal-cache-stage
# After transferring the staged directory to the receiving machine:
lake cache unstage /path/to/factoidal-cache-stage
lake build <targets>
```

A remote distribution pipeline for those artifacts is still to be wired. The
existing F* checked-cache is not a Lean cache. Mathlib's `lake exe cache get` is
specific to Mathlib dependencies; adding Mathlib to this browser for caching would
add an unrelated dependency. Preserve compiler, platform and native flag identity.

For the native host, use one `CARGO_TARGET_DIR` for the related crates so Cargo can
reuse compatible dependency artifacts. The existing `LAB_CCACHE=1` route remains
opt-in; set a deliberate disk budget and record hits/misses when using it.

## Measured cache and generator results

These measurements use Lean 4.33.1 at core commit
`5e193b5abe6221d3a4d90b3899767c7a1d6d0068`. They concern the realm target and
generator, not a complete browser rebuild or device frame rate.

| Run | Wall time | Result |
| --- | ---: | --- |
| Cold `lake build bubblepop-realm` | 1,169.483 s | 829 jobs completed |
| Same target in a fresh detached checkout, shared Lake cache | 15.739 s | 820 reused results, nine input/archive jobs, zero compilations |
| Existing native realm generator | 0.682 s | 111,884 KiB peak RSS |
| Same generator through `lake env lean --run` | 24.894 s | 1,199,316 KiB peak RSS; identical generated bytes |

The fresh-checkout trial verified equal device/inode pairs, hashes and read-only
modes for `Rendering/Layout.olean`, `Rendering/Layout.c.o.export` and the realm
executable. Each was hard-linked to the existing artifact, with three links during
the trial. The temporary checkout was subsequently removed without clearing the
shared cache. Other work was running on the host; these are observed runs, not a
claim about every machine's performance.

The cold realm build's largest C job was `Rendering.Layout:c.o` at 705 s; the next
were `JS.Interp:c.o` at 155 s and `Rendering.Style:c.o` at 59 s. The separate job
durations overlap and must not be added as elapsed time. The native renderer can
reuse Lake's generated C, but its heartbeat override and platform-specific linker
settings mean it cannot substitute arbitrary realm object files.

The native and interpreted generators each emitted 3,076,449 bytes with SHA-256
`835fe0c120922f84af128e89ae11849d2d39921e9f3ba3cdcc4656bbd319bdc5`.
This also matches the generated realm source of the browser build. An interpreted
cold path is feasible for this input, but switching every build to it would add
about 24 s to this measured warm generator run. A Lake-tracked generated-source
target, with its actual generator/import/prelude inputs, is a better candidate for
further evaluation than a permanent unconditional interpreter switch.

The native C control used ccache 4.14.4, a 512 MB cache bound and the existing
`LAB_CCACHE=1` entry point. Direct and cached compilations produced identical
objects; the repeat was a direct hit. The local cache was configured with
`compiler_check=%compiler% --version`, so the `elan`/`leanc` wrapper reports the
underlying compiler identity. This trial used one pinned toolchain; arbitrary
compiler/sysroot changes still require a deliberate cache scope.

## Remote handoff, using the existing builder

Inspection of `danbri/factoidal-builds` at
`b80aa5e3ce855ef9ff03a6e7ea49d5283fe2b54a` found ordinary GitHub Actions caches of
`core/formal/lean4/.lake` and native C object caches. The downloadable product
artifacts contain binaries and provenance, not the Lean development closure.
The Linux native worker restores those caches but does not save its expanded
`.lake` tree after building the additional browser targets.

The next useful addition is an export after an existing successful native build:
record that built target/facet closure with Lake's mappings output, stage it with
`lake cache stage`, and publish a checksummed artifact plus producer/toolchain/
platform manifest. A developer can verify it and use `lake cache unstage` with the
existing shared-cache helper. This does not need a new builder or cache service.

The export must include nondefault `bubblepop-realm` and `BubblePopRealm` targets;
exporting only the default library build would miss the measured cold work. Lab
modules remain outside Lake's graph and need the separate migration described
above. CI's custom native C cache and local ccache also have different formats;
enabling both blindly would introduce another cache layer rather than a supported
artifact handoff.

## Online research and useful skills

Sources were checked on 6 December 2026. Lake behaviour was compared with the
project's pinned **Lean 4.33.1** source, not just the moving latest manual.

| Source | Use here |
| --- | --- |
| [Official Lake manual](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) and [4.33.1 CLI help](https://github.com/leanprover/lean4/blob/v4.33.1/src/lake/Lake/CLI/Help.lean) | Shared artifact cache, focused build facets and staging/unstaging |
| [4.33.1 package configuration](https://github.com/leanprover/lean4/blob/v4.33.1/src/lake/Lake/Config/PackageConfig.lean) and [build traces](https://github.com/leanprover/lean4/blob/v4.33.1/src/lake/Lake/Build/Common.lean) | Read/write cache settings, restoration and the audit-log boundary |
| [Official Lean skills](https://github.com/leanprover/skills) | General Lean proof and environment conventions; no need to install the whole collection |
| [Official profiling skill](https://github.com/leanprover/lean4/blob/master/.claude/skills/profiling/SKILL.md) | Native CPU profiling with `samply` and demangled Firefox profiles when profiling is warranted |
| [Community cycle-engine guide](https://github.com/cameronfreer/lean4-skills/blob/main/plugins/lean4/skills/lean4/references/cycle-engine.md) and [profiling guide](https://github.com/cameronfreer/lean4-skills/blob/main/plugins/lean4/skills/lean4/references/profiling-workflows.md) | Version-tested target selection and profiler command-line examples |
| [Lean Beam compatibility](https://github.com/leanprover/lean-beam/blob/main/docs/COMPATIBILITY.md) | Current supported window excludes 4.33.1; do not introduce this workflow helper or change the compiler just to obtain it |
| [Lean action configuration](https://github.com/leanprover/lean-action/blob/v1/action.yml) | GitHub cache is enabled by default independently of automatic build configuration |

These references supplement the existing repository skills. No external skill
bundle, new cache framework, Mathlib dependency or duplicate Lean package was added.

The next structural gain is to register the lab graph in the existing Lake
project. Track `WebShell`'s two embedded pages and `WebBuild`'s metadata as narrow
input dependencies. Preserve one module inventory and update the native, Wasm,
device and witness consumers to use Lake's artifacts directly. Attaching volatile
metadata to the whole library, or copying all artifacts to a second directory,
would defeat the intended improvement. Clean, warm, branch-switched and interrupted
build comparisons are acceptance requirements for that migration.

## Validation and exact scope

The engine and Rust runtime checkpoint is
`5e193b5abe6221d3a4d90b3899767c7a1d6d0068`. Subsequent changes in this PR repair the
Linux build gate, add its regression controls and size reference, and record this
evidence. They do not change the Lean or Rust implementation tested at that
checkpoint. The separate exact-commit hosted Linux gate is still required before
merging the final PR head.

| Check | Result |
| --- | --- |
| New Lean helper statements | All four pass in the integrated module; axiom reports above |
| Lean lab tests | All 20 test modules pass |
| Native CPU raster checks | 16 pass, zero failures |
| Ordinary desktop Rust tests | 50 pass, zero failures; the 92 ignored cases are accounted for separately |
| Retained browser runtime suite | 87 pass, zero failures; 38.50 s; 55 filtered out |
| Build orchestration and binary-gate controls | 11 pass, including both real ELF controls |
| Existing incremental skip-rule controls | Seven pass |
| Initial checkpoint premerge against main `73ff37d` | Six checks pass across 121 changed files; all dependencies present |
| Initial checkpoint PR workflows | All six pass, including the full Lean corpus/integration workflow and native platform compiler checks |

The runtime filter is the existing `--ignored --test-threads=1 --skip 'gpu::'
--skip 'measure_'` selection. It excludes three GPU/picture cases and two timing
cases. The 87 cases use the same full library for `FOAFNAUT_TEST_ENGINE` and
`FOAFNAUT_TEST_STREAM_ENGINE`, the current 56-entry font manifest (38 fonts plus
licence/author files), `FOAFNAUT_AUDIO_SINK=null` and `FOAFNAUT_LEAN_THREADS=2`.
Cargo's runner removes the certificate override variables at test-process startup,
as required by the existing native TLS tests. An 8 GiB address-space bound and
`LEAN_STACK_SIZE_KB=131072` were retained. This is headless engine/host evidence;
it does not drive an installed UI or an Apple/Android device.

The library's own `engineBuild` operation reports the exact checkpoint, a clean
working tree, build time `2026-12-06T11:01:51Z` and `release=false`. Its SHA-256 is
`88a7938e1780135cfc79e77c2ad9401a08d1467d195b6b3331c7a3167e21b9f6`.
The generated source witness agrees with that commit and binary hash. Shared
library checks pass for C-library-only dependencies, no GMP symbols, both native
HTTP transcript/lifetime checks, and both existing render budgets.

The first native build attempt took 44m26.874s and stopped at the native runtime
stage because the host had neither system `clang++` nor the libc++ development
headers. That failed attempt had already passed the 20 Lean test modules and 16
native raster checks and completed the generated-C compilation. It is not
reported as a successful full build. Verified Debian libc++ development headers
were extracted locally and used with the Clang and libraries already bundled with
Lean. The runtime's existing differential check then passed 1,021 texts with zero
mismatches.

Recovery at the same clean commit completed in **53.301s**, with `LAB_SKIP=1`,
`LAB_CCACHE=1` and `LAB_TESTS=0`. The already-passed Lean and raster suites were not
repeated in that run. Fresh lab and HTTP hygiene checks still ran; 57 Lean modules
and 683 C objects were skipped, ccache recorded 28 hits and one miss, and the
fresh counts permitted omission of the second Lean pass. The shared-library
checks and subsequent 87 runtime cases used the completed recovery output.
This recovery timing is not a claim about a full suite with tests enabled.

The [validation receipt](20261206-native-startup-validation.json) records the
engine identity, test selections, cache observations and limitations. The
exact-SHA `factoidal-builds` Linux run and installed-package/device acceptance
remain open. The connected GitHub tools do not expose workflow dispatch and the
browser session was signed out when checked; local and PR checks do not replace
that required hosted run.

The setup used one prebuilt Lean 4.33.1 installation and Rust 1.100.1. This host's
home directory is a memory filesystem, so the toolchains and shared caches were
placed on workspace disk. Under the existing 8 GiB virtual-memory bound, Lean's
default 1 GiB reservation per thread initially refused thread creation. The
documented `LEAN_STACK_SIZE_KB=131072` setting retained the memory bound while
allowing the build to proceed; this is a build environment setting, not a change
to browser runtime limits. Early failed setup attempts are not passing builds.
