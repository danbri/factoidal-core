# Browser build resource profile — 2026-12-15

## Scope and pins

This records bounded local compiler checks at core source
[`7594d443d08a1625ae464a268af9c05b0e820d92`](https://github.com/danbri/factoidal-core/commit/7594d443d08a1625ae464a268af9c05b0e820d92),
using Lean **4.33.1**, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. No production source, proof,
toolchain, optimiser, allocator policy, gate or budget changed for these checks.

The module profiles and operating rules are in
[CLAUDE.md, Agent Work Strategy](../CLAUDE.md#agent-work-strategy).
Interp alone uses `-j1 -s16384 -DElab.async=false`; Gamut and Page use
`-j1 -s16384` with default scheduling. Other dependency compilers retain
`-j1 -s131072`. Lake uses one ordinary worker and a 16 MiB stack environment;
`LEAN_MAIN_USE_THREAD` is unset. External configuration copies change only
the approved weak arguments; package and source paths remain unchanged.

## Method and failure discipline

Every phase retains the **4,294,967,296-byte per-process address-space cap**
and **4 GiB free-disk floor**. Dependency discovery uses the pinned compiler's
source-header dependency output. Hash checks bind the source, configuration,
toolchain and outputs. Build one module target at a time in dependency order,
from explicit `formal/lean4` cwd, with a 600-second per-target deadline and a
predeclared total bound. Page preparation used 180 seconds for discovery and
3,600 seconds for its 376 serial dependency commands. Stop at the first
failure, retain its exit status and logs, and make no automatic retries.
Replay the original build command after preparation.

The previous uniform 128 MiB profile was insufficient for Interp. Its
unchanged source failed after 54.034 seconds with 128 MiB stacks and after
56.036 seconds with 16 MiB stacks. Reducing the stack alone did not resolve
that module. `-j1` does not limit the process to one OS thread. Also, pinned
[`shell.cpp`](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/util/shell.cpp)
initialises the runtime before applying stack options, and
[`libuv.cpp`](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/runtime/libuv.cpp)
starts its thread during that initialisation. Later stack settings do not
resize that early thread. No SDK patch or allocator tuning was adopted.

## Scheduling preserves the checking and compilation paths

In pinned
[`CoreM.compileDecls`](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/CoreM.lean),
`Elab.async=false` waits for `env.checked`, then calls the same local
`doCompile` and `compileDeclsImpl`. In
[`AddDecl`](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/AddDecl.lean),
it runs the same `doAddAndCommit` and `addDeclAux` synchronously. Kernel
checking remains controlled by the independent `debug.skipKernelTC` option,
which stays false. The option changes scheduling; other runtime threads
remain.

Both scratch controls explicitly required synchronous elaboration and
kernel checking enabled. The positive control used `addAndCompile` for a
valid Nat declaration, checked its value 7 with a guard and an `rfl`
theorem, and reported no axioms. The negative control passed `Bool.true` as
a Nat declaration body through the same API. It reached the kernel, failed
with a declaration type mismatch and exit 1, and produced no C or olean.
**These controls do not prove the compiler.** They test that valid work
completes and invalid declarations are refused with the selected option.

## Completed local evidence

| Check | Result | Elapsed time |
| --- | --- | ---: |
| Interp, direct synchronous probe | Passed | 96.373 s |
| Interp, canonical Lake `:c` | Passed; one actual Lean invocation | 124.102 s |
| Page, canonical Lake `:c`, default async | Passed; one actual Lean invocation | 12.008 s |

The Interp C, olean, ilean and setup bytes are identical between the direct
and canonical **synchronous** checks. This is not an async/sync comparison:
the async attempts failed without outputs. Page compiled after all 376
dependency commands passed; all 377 source hashes and 1,128 dependency
artifact hashes remained unchanged. Its closure does not contain Interp.
Gamut's earlier 16 MiB direct check passed in 47.505 seconds; its source hash
is unchanged at this checkpoint, and subsequent Lake checks reused its
valid artefacts. A fresh Gamut compile is not claimed here.

Immutable report identities:

| Receipt | SHA256 |
| --- | --- |
| Interp controls, `controls-report.json` | `3c859d904a268e6a6982fb69858d82dfc8d74d1a9036c69ed0f2cadac433b1d0` |
| Interp canonical check, `canonical-report.json` | `c4460d53236ac5b7ff939f7808ee6df528ff49a41ba45023f3a5e409065b47dd` |
| Page preparation and canonical check, `report.json` | `430d1b8f955b414ec1e539b30d57b1ceda8d5b2fe3f98f48fab6a2ad461aa5c2` |

The controls retain their sources, compiler arguments, logs and failure
receipts. The module reports retain source/configuration/toolchain hashes,
actual compiler commands, resource observations and output hashes. These
are compiler checks, not renderer benchmarks or proofs of runtime bounds.

## Hosted diagnostic: running, no size verdict

The [published diagnostic workflow](https://github.com/danbri/factoidal-core/blob/5897224c758472128a6210db4b095f270664efa8/.github/workflows/diagnose-browser-size.yml)
at commit `5897224c758472128a6210db4b095f270664efa8` checks out the exact
`7594d443` source above. Its workflow SHA256 is
`f4691c3bdd2ec2a5bad66d61c91efa4a1a039cd1505205ed7252104dd018444e`.
[Run 49426693270](https://github.com/danbri/factoidal-core/actions/runs/49426693270)
(candidate-only browser-size diagnostic) is running at this record's
checkpoint; **no raw Wasm or Brotli size verdict is available yet**.
It preserves failures and available evidence and does not publish a release.
Its eventual result is a diagnostic, not a substitute for the required
final-head Linux and rendering A/B gates. This record claims no native/Wasm
speed improvement or final browser-size pass.
