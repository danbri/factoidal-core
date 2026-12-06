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

| Declaration | Statement | Isolated axiom report |
| --- | --- | --- |
| `WebDocument.startupScriptCount_eq_zero_iff` | Zero exactly when the executable descriptor list is empty, modules are zero and handlers are disabled | `propext`, `Classical.choice`, `Quot.sound` |
| `WebDocument.startupScriptCount_pos_of_modules` | A positive module count implies a positive startup count | `propext`, `Quot.sound` |
| `WebDocument.startupScriptCount_pos_of_handlers` | Enabled handlers imply a positive startup count | `propext` |
| `WebDocument.startupScriptCount_of_data_only` | Data-only descriptors with no modules or handlers contribute zero | `propext`, `Classical.choice`, `Quot.sound` |

These statements concern the executable inspection aggregate. They do not prove
HTML conformance, script execution, FFI transport or device behaviour. The initial
checks used the exact new declarations with the repository's JSON type under Lean
4.33.1; the integrated engine result is recorded below separately.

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

## Validation state

- Four exact-source helper statements passed the isolated Lean check with the
  axiom sets above; full lab integration is pending at this checkpoint.
- The targeted native transport test passed: one test passed, 141 filtered, with
  the complete desktop test binary compiled. Formatting and diff checks passed.
- Nine fake-toolchain build-record cases and seven existing incremental skip-rule
  cases passed. They test orchestration and invalidation, not Lean engine output.
  The lightweight `check-lean-build-tools.yml` workflow runs both suites without
  installing Lean or launching a full corpus build.
- Matching native engine, retained runtime suite, actual build timings, exact-SHA
  hosted Linux gate and installed-package acceptance remain pending.

The setup used one prebuilt Lean 4.33.1 installation and Rust 1.100.1. This host's
home directory is a memory filesystem, so the toolchains and shared caches were
placed on workspace disk. Under the existing 8 GiB virtual-memory bound, Lean's
default 1 GiB reservation per thread initially refused thread creation. The
documented `LEAN_STACK_SIZE_KB=131072` setting retained the memory bound while
allowing the build to proceed; this is a build environment setting, not a change
to browser runtime limits. Early failed setup attempts are not passing builds.
