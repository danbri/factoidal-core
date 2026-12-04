# BubblePopJS JIT: proven equivalent to the interpreter

**Ruling of 2026-11-27 (owner, CLAUDE.md "No V8, no engine of another browser").** Tier 3 below
names "the host's engine" that runs a generated module (V8 on the Hub and in the Deno host). That
route is withdrawn for the browser: generated code runs on our own engines only (BubblePopWASM, or
machine code from our own templates). The host-engine text is kept below as the record of the
earlier design.

Copied to `main` on 2026-11-27 from branch `wip/jit-c` (PR 486,
https://github.com/danbri/factoidal-core/pull/486), unchanged below this note, so that its
measurements stay findable when PRs 475, 476 and 486 are closed. Since then, tier 1 landed as the
run's `Mode` parameter (PR 557), and tier 2 as a property cache was measured and not landed
(`designissues/2026-11-25-tier2-property-reads.md`). Order of work from 2026-11-27: CLAUDE.md,
"BubblePopJS JIT: order after tier 2".

Status: design draft, 2026-11-15. Tracking issue:
[BubblePopJS JIT: proven equivalent to the interpreter](https://github.com/danbri/factoidal-core/issues/471). Related: [BubblePopJS plan and key results](https://github.com/danbri/factoidal-core/issues/378),
[the plan record](https://github.com/danbri/factoidal-core/blob/claude/foafnaut-perf-bottlenecks-7hpt38/docs/designissues/2026-11-09-bubblepopjs-plan.md),
[WasmVM AOT record](designissues/2026-11-08-wasmvm-aot.md).

## Goal

BubblePopJS gets faster tiers of execution, and every tier is proved to compute what the
interpreter computes. "The interpreter" is the definitional evaluator of
[`JS/Interp.lean`](../formal/lean4/L4Factoidal/JS/Interp.lean): `evalExpr`, `evalStmt`,
`callClosure` and the rest of its mutual block, over the heap of `JS/Value.lean`, in the monad
`EStateM Abrupt Heap`. It is the reference: a tier is correct when it gives the same
`EStateM.Result` as the evaluator, which is the same value or the same abrupt completion
(a thrown JavaScript value, or a halt: fuel, step budget, full heap) together with the same
heap, so the same console output, the same DOM commands and the same step count.

The JIT targets the speed of pure JavaScript execution. The cost of the bridge between scripts
and the DOM (Wikipedia script turns of 30 to 65 s) is separate work and is not in this record.

## Where the engine is today

- The evaluator: about 10,600 lines, one mutual block of structural recursion on a fuel
  argument (`termination_by structural`), so every function is total and has equation lemmas.
  `defaultFuel` is 2^31 - 1; fuel falls by one for each nested evaluation and each loop
  iteration. The script's real budget is `Heap.steps` (`tick`, `tickCall`, `charge`).
- The resolver ([`JS/Resolve.lean`](../formal/lean4/L4Factoidal/JS/Resolve.lean)): names to
  `Expr.local name hops idx`, function layouts (`FunInfo`). A slot is a hint: `lookupLocal`
  compares the slot's name with the name and falls back to the plain lookup, so a wrong hint
  costs time, never a wrong value.
- The register machine ([`JS/Compile.lean`](../formal/lean4/L4Factoidal/JS/Compile.lean),
  `vmLoop`): functions whose environment no closure can keep (`frameLocal`) with plain
  parameters, and top-level loops (`Stmt.compiled`). It is on by default (`useVm`) and it is
  **not proved**: it is tested by running Test262 and the benchmarks with it on and off.
  In the terms of this record it is an unproved tier, and the work below either proves it or
  replaces it.
- Theorems about the evaluator today are about helpers (number conversions, `tick`, keys,
  descriptors: `JS/Theorems.lean`). No theorem unfolds `evalExpr`.

## Why tier 1 is data, not Lean closures

"Compile once to Lean closures" (each node becomes a `Nat → Ctx → M Value` made once) is the
classic closure-compilation JIT. In Lean it cannot be cached where the evaluator could find it:

- the heap cannot hold a closure over `M`, because `M` is a state monad over the heap
  (a field of type `… → EStateM Abrupt Heap Value` inside `Heap` is not strictly positive);
- the syntax tree (`FunInfo`) is defined before the heap and the monad, so it cannot name the
  closure's type either;
- a code table threaded outside the heap would have to be an argument of every function of the
  mutual block.

So tier 1 is a **pre-resolved tree**: first-order data that the resolver computes once per
function and stores in the syntax tree, as it already stores `FunInfo.code` for the register
machine. The evaluator runs it. This keeps the property that matters for proof: the tier is a
term of the same mutual block, so its correctness is a local statement, proved by unfolding
both sides one step, with no induction over the whole block.

## Tiers

| Tier | What runs | Where | Proof |
| --- | --- | --- | --- |
| 0 | The evaluator on the resolved tree | everywhere | the reference |
| 1 | Pre-resolved tree: specialised nodes chosen once at resolve time (resolved slots, fused leaf operations, blocks known to need no environment, constant conditions, numeric fast paths) | everywhere, every function (closures included) | `rewrite_sound` for each specialisation: the evaluator on the specialised node equals the evaluator on the node it replaces, for every fuel, context and heap |
| 2 | Inline caches over shapes, with guards and deoptimisation to tier 0/1 | everywhere, after shapes and interned keys land (stage C of the plan) | `ic_sound`: guard true implies the cached path equals the lookup; guard false runs the tier-0 path from the same state |
| 3 | Generated WebAssembly run by BubblePopWASM (`WasmVM.Aot` path), later machine code from build-time templates | hosts with a WebAssembly engine (the Hub), later native | `template_refines` against `WasmVM.Spec`, plus a composition lemma; the Wasm engine is trusted as stated below |

The register machine sits between tier 1 and tier 2 in speed. Its compiler gets the tier-1
treatment later (one `step_refines` lemma per instruction against a register-to-slot relation),
or its instructions are rebuilt as tier-1 nodes, whichever proves cheaper.

## The equivalence statement

For each tier T there is a compile function `compileT` from the resolved tree, and the theorem

```
∀ fuel ctx heap e,  runT fuel ctx (compileT e) heap = evalExpr fuel ctx e heap
```

(and the same for statements, statement lists and function bodies). Equality in
`EStateM Abrupt Heap` is the strongest simulation there is: equal value, equal abrupt
completion, equal final heap. Because the heap holds the console output, the host's command
queue, the step counter and the call depth, an equal heap means an equal observable trace.

Two consequences shape the proofs:

- **Fuel is mirrored, not bounded.** A specialised node consumes fuel exactly as the nodes it
  replaces: where the original evaluates a child at `n` and a grandchild at `n - 1`, the
  specialised node matches on the fuel and runs out at the same point with the same
  `halt "fuel"`. The theorem holds for every fuel, not only for large fuel.
- **Steps are mirrored.** `tick`, `tickCall` and `charge` happen at the same points with the
  same arguments, so a script stops at its step budget at the same place in every tier. A tier
  that wants to batch steps (charge a loop's ticks at once) needs a separate theorem that the
  batched charge and the sequence of ticks agree, as `fused_charges_parts` does for WasmVM.

### From local lemmas to the whole run

Tier 1 lives in the evaluator's own mutual block, so the dispatch to it is part of the
evaluator. The local lemma for a specialisation states that the evaluator on the specialised
node equals the evaluator on the original node, with every sub-evaluation done by the same
functions. Since the resolver only ever replaces a node by a specialisation whose lemma holds,
the evaluator run on the specialised tree equals the evaluator run on the unspecialised tree,
by induction on the tree (each rewrite is applied below a node whose evaluation is congruent in
its children). The end-to-end theorem is stated over the tree transformation:

```
∀ fuel ctx heap s,  evalStmts fuel ctx (Tier1.stmts s) heap = evalStmts fuel ctx s heap
```

The fallback is the identity: a node that tier 1 does not handle is left as it is, and the
identity case of the theorem is `rfl`. So "fallback = interpreter" is proved by construction.

### Guards and deoptimisation (tier 2)

A cached fast path has a guard the machine tests (object tag, shape id equal to the cached one,
slot in range). The theorem has two halves:

- guard true: the cached result equals the result of the full lookup on the same state
  (`ic_get_sound`, `ic_set_sound`, from an invariant that a shape id determines the key-to-slot
  map, `shape_lookup_sound`);
- guard false: the node runs the tier-0 code from the state the guard saw. Deoptimisation is
  then not a jump into a different machine: the tier-0 code is the else-branch of the same
  node, so the resumed state is the very state the interpreter would have had, and the
  simulation relation is equality. A tier that keeps values in registers (tier 3, the register
  machine) deoptimises by writing the registers back to the environment slots; the relation is
  "the environment slots equal the registers mapped through the layout", and the lemma is that
  the write-back gives the interpreter's state.

### Termination and fuel

All tiers are total Lean functions, so there is nothing to prove about the tier's own
termination. Fuel is a structural argument; the step budget bounds the run in practice; the
call depth (`maxDepth`) bounds recursion. A tier never adds a loop that the evaluator does not
have; batched work is charged through `charge`.

## What is trusted

- Lean's kernel for the proofs; Lean's compiler and runtime for the evaluator and the tiers
  alike (the tiers add no new trusted code: they are Lean functions).
- Tier 3 adds the WebAssembly side: the relation between `WasmVM.Spec` and the host's engine
  that runs the generated module (the host engine is trusted to implement WebAssembly), and the
  encoder of `WasmVM.Aot`. Machine code later adds one new trusted primitive (writing and
  running executable pages), not started without a separate decision.
- No `sorry`, axioms, `native_decide`, `unsafe` or `implemented_by` anywhere in a tier.

## How equivalence is also tested

Proofs cover the tier's logic; tests cover the build and the parts not yet proved:

- the Test262 tree run with each tier on and off (`leanjs test262 … --list`), verdict by verdict,
  must be identical, with any difference a failure of the change;
- the benchmark corpus (`bubblepop_perf/realworld.py`) on each tier, answers compared with
  QuickJS-NG (differential only: QuickJS-NG is a reference engine, never a fallback);
- `JS/RegressionTests.lean` `#guard`s run with the tier on.

## Performance targets and benchmarks

Measured with `leanjs bench` and the corpus, interpreter and tier on the same build:

- tier 1: at least 1.3 times faster than the evaluator on code the register machine does not
  take (functions with closures, top-level code), and no slower anywhere;
- tier 2: property reads on a monomorphic site at least 3 times faster than the evaluator;
- tier 3: within 3 times of QuickJS-NG on `fib(30)` on the Hub;
- the plan's key results (`fib(30)` at most 30 ns a call, corpus within 2 times QuickJS-NG)
  remain the overall measure.

Benchmarks: `fib`, loops with closures (`for` with `let` in a function that makes a closure),
string building, object property loops, and a real-script workload (a library bundle from the
corpus).

## Where the time goes (measured)

`leanjs` at `5029cc163` on the Mac, a function that makes a closure (so the register machine
does not take it), one million iterations, best of one run each:

| Loop body | ns per iteration |
| --- | --- |
| empty (`for (var i = 0; i < N; i++) {}`) | about 160 |
| `s = s + i` | about 270 |
| `s = s + i * i` | about 360 |
| `s = f(s)` (a call) | about 450 |
| `s = s + o.x` | about 290 |

A sampling profile of the empty loop: more than half of the time is allocation and freeing
(`lean_alloc_ctor`, `mi_free`, `mi_malloc_small`, reference counts, and the thread-local
lookup of the allocator, `_tlv_get_addr`, alone about 18%). Each call of a monadic function of
the evaluator returns a fresh `EStateM.Result`, and each number is a boxed `Value.num`. Writing
`tick` so that it updates the heap in place made no measurable difference, so the heap copies
of `get`/`set` are not the cost; the number of monadic calls per JavaScript operation is.

So tier 1 earns its speed by **fewer evaluator calls per operation**: a specialised node does
in one call, often with no monadic call at all, what the plain tree does in four to eight, and
it falls back to exactly the plain calls whenever its fast path does not apply.

## Tier 1 in this branch

[`JS/Tier1.lean`](../formal/lean4/L4Factoidal/JS/Tier1.lean) rewrites each function body once,
after the resolver and after the register machine's compiler has seen the plain tree, behind the
flag `Tier1.enabled`. It does not enter generator or async bodies (their machine matches on the
syntax), patterns, or top-level loops compiled for the register machine. Four nodes:

| Node | Stands for | Fast path | Theorem |
| --- | --- | --- | --- |
| `incLocal pre inc x h i` | `update pre inc (local x h i)` | a number in a writable slot is read and written in place, with no call of `lookupLocal`/`assignLocal` | `incLocal_eq` |
| `setLocal x h i v` | `assign none (local x h i) v`, `v` not a function expression | no `evalRef`, no pair of options, no `putTarget`; an initialised writable slot is written in place | `setLocal_eq` |
| `arith op a b` | `binary op a b`, `op` one of `+ - * /` | numbers from leaves and nested `arith` nodes combined with no step of the monad (`pureNum`); else the code of `binary` | `arith_eq` (with `arith_fast`, `operand_eval`) |
| `blockN ss` | `block ss`, `ss` declares nothing lexical | no `evalBlock`, no `enterBlock`, no scan of the statements | `blockN_eq` |

Each theorem in [`JS/Tier1Proofs.lean`](../formal/lean4/L4Factoidal/JS/Tier1Proofs.lean) is an
equality of functions of the heap in `EStateM Abrupt Heap`, for every fuel and context, with the
same children on both sides. `tE_incLocal`, `tE_setLocal`, `tE_arith` and `tS_blockN` state that
the pass makes each node only from the node its theorem names, under that theorem's side
condition. The proofs use only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). They unfold the evaluator's equations by definitional unfolding (`rfl`): the
generated equation lemmas of the 8,000-line mutual block time out, definitional unfolding at a
known constructor takes milliseconds.

Not mechanised: the step from the local equalities to whole runs (above, "From local lemmas to
the whole run"). It is the next proof task: state the evaluator as the fixed point of one
functional over a record of its functions, then the step is one induction on fuel.

### Measured (Mac, 2026-11-15, `5029cc163` against `wip/jit`, best of 3, other builds running)

- Test262, the 6,301 files of the tree: 5,871 pass, 426 fail, 4 skip on both; the verdict lists,
  failure messages included, are identical.
- The real-world corpus (`bubblepop_perf/realworld.py`, lodash, acorn, pako, marked,
  immutable): the same answers on all five; run time over the interpreter 0.97, 1.05, 0.93,
  0.97, 1.00.
- Loops in a function that makes a closure (the register machine does not take them):
  empty `for`, 3 million iterations, 0.59 to 0.54 s; `s = s + i*i - 1` 1.30 to 1.21 s;
  `while (i < n) i++` 0.61 to 0.58 s; a call per iteration 0.48 to 0.46 s.

So tier 1 as it stands gives 5 to 10% on loops and nothing measurable on real code: below the
target of 1.3. The profile explains it: the cost is per evaluator call (the result object, the
reference counts of the tree and the context, the large frame of `evalExpr`), and these four
nodes remove one or two calls from operations that take five to nine.

### Findings for the next steps

- Parameters of the tree and the context are owned, so every call increments and decrements
  them. Marking them borrowed (`@&`, which changes no definition and so needs no proof) made
  loops with work in them 10 to 20% faster (an assignment, a call) and the empty loop 35%
  slower, in one trial build: the hot functions disagree
  on ownership. Worth a systematic pass.
- `evalExpr` is one function with every case of the language: a large frame on each call. Tier
  1 nodes that run whole loops in a small function of their own (a `for` whose test, update and
  body are tier-1 nodes) avoid both the frame and most result objects. Their proofs follow the
  pattern here, with an induction on fuel for the loop.
- Writing `tick` to update the heap in place changed nothing measurable.
- Tier 2 (shapes and inline caches) needs the heap layout of stage C of the plan
  ([#378](https://github.com/danbri/factoidal-core/issues/378)); the guard-and-fallback pattern
  of `arith` (guard: both operands known numbers; else the original code) is the pattern its
  proofs will follow.

## Region code: every function on the register machine (measured 2026-11-15)

Rank 1 of the design review: a function body the register code does not take (it makes a
closure, has parameters that are not plain, uses `arguments`, `try`, `switch`, ...) is
compiled as region code (`Compile.compileRegion`, `Code.region`). Its variables stay in the
evaluator's environments, registers hold temporaries only, register 0 holds `this`, and
anything the compiler does not handle runs in the evaluator from inside the machine
(`evalE`, `evalS`, with `break`, `continue` and `return` completions mapped back). Blocks
and `for (let ...)` loops make, copy, release and leave environments exactly as the evaluator
does (`enterBlk`, `newEnv`, `copyEnv`, `popEnv`), so the heap is the evaluator's heap at
each instruction boundary up to the register scratch fields. Generators and async functions
stay on their own machine; a script with direct `eval` or `with` stays unresolved.

The `for` loop now ticks, copies, updates and tests in the order of `forLoop` (register code
too).

Tools: `BUBBLEPOP_VMSTATS=1 leanjs run F` counts calls by how they ran and, for the tree,
why the register code did not take the function (computed only when counting);
`BUBBLEPOP_VM=off|noregion`; `bubblepop_perf/tiershare.py` splits a `sample` profile between
the register machine and the tree; `bubblepop_perf/wikilike.js` is a closure-heavy script in
the style of a wiki's start-up code (an original construct).

Proved (`JS/RegionProofs.lean`): with the machine or region code off the wrapper statement is
the body one unit of fuel later (`compiled_off`, `compiled_noregion`, `block_is_body`,
`enterBlock_plain`); `pushEnv` puts the record at the slot it answers, with its parent
(`pushEnv_get`, `pushEnv_parent`). Tested, not proved: the instructions against the
evaluator. Test262 (6,301 files): off, register code only, and region code give identical
verdict lists, failure messages included (5,871 pass, 426 fail, 4 skip). The corpus gives
the same answers in all three modes.

Measured (Mac, loaded by other builds, best of 3, user CPU seconds, whole run incl. load):

| Workload | calls in register code before / with regions | tree time share before / with | off | register only | regions |
| --- | --- | --- | --- | --- | --- |
| lodash 4N | 98.9% / 100% | 5% / 6% | 0.77 | 0.40 | 0.40 |
| acorn 4N | 86% / 100% | 52% / 28% | 0.95 | 0.80 | 0.80 |
| pako 4N | 98.4% / 100% | 42% / 13% | 1.94 | 1.73 | 1.71 |
| marked 4N | 66% / 100% | 65% / 7% | 0.20 | 0.21 | 0.20 |
| immutable 4N | 95% / 100% | 13% / 4% | 1.27 | 0.80 | 0.78 |
| wikilike 200 | 67% / 100% | 78% / 40% | 0.31 | 0.29 | 0.33 |

Loops in a function that makes a closure (3M iterations; `callper` 1M): empty `for` 0.57 /
0.54 / 0.44; `s = s + i*i - 1` 1.17 / 1.20 / 0.88; `while` 0.52 / 0.51 / 0.44; a call per
iteration 0.58 / 0.53 / 0.39; a closure call in a `let` loop 0.56 / 0.54 / 0.47.

Findings:

- The premise that real libraries run in the tree does not hold for this corpus: 66 to 99%
  of dynamic calls already ran in register code (the callbacks are small and frame-local;
  the closure-making outer functions run once).
- Region code takes the rest (100% of calls) and moves 30 to 60 points of time from the
  tree to the machine, with no change in run time on the corpus (within noise) and 1.1 to
  1.4 times on closure-heavy loops.
- Where the time is: helpers both machines call (property reads and writes, built-ins,
  allocation and freeing, boxed numbers in environment slots) and, inside the machine, the
  dispatch of `vmLoop` itself (60% of an arithmetic loop's samples are in `vmLoop`'s own
  frame: boxed `Instr`, `Nat` registers and program counter).
- Go/no-go: **no-go** for 2 times on the corpus by rank 1. The register machine over the
  whole register-machine-to-tree gap is 1.0 to 1.9 times on the corpus already (off against
  on), and region code adds nothing measurable there. The next gains are rank 2 (stage C:
  word values, flat heap, shapes and inline caches) and rank 4 (flat instruction words,
  `USize` counters), as the review says. Region code is still worth keeping as the single
  machine that later work proves (`compile_correct` covers every function), and it is
  needed for unboxed locals in closure-making functions.

## Stage C spike: the inner loop, and where stage C pays (measured 2026-11-15)

Branch `wip/jit-c` on `wip/jit-vm`. What was measured first, then what was built.

Where the register machine's time goes. `vmLoop` is one function with an arm for every
instruction, in the evaluator's monad. A loop of number instructions in a frame-local function
(`s = s + i*i - 1`) retires about 1,500 machine instructions per iteration, about 200 per
register-machine instruction, all in `vmLoop`'s own frame (no calls, no allocation). A model of
the same arms in a small function (`bubblepop_perf`-style standalone file, not committed) runs
them in about 90; the same model with flat `UInt32` instruction words and `USize` counters in
about 75. So the size of `vmLoop` costs about 2 times on dispatch, and flat words add about 1.2
times on top: the instruction encoding is not where the time is.

What was built:

- `JS/VmFast.lean`, `vmFastGo`: the register machine's inner loop, a small function over the
  same state (instructions, registers, float registers, the heap). It runs moves, constants,
  number arithmetic and comparisons on number registers, jumps, the step of the budget, the
  heap's fast property read (`HeapOf.fastGetV`), dense array elements, environment slots
  (`getUp`, `setUp`) and the global-name cache. Each arm is `vmLoop`'s arm for the instruction
  written with the same expressions; where an operand fails its test, it stops and `vmLoop` runs
  that instruction. A number written into an environment slot reuses the old number's box
  (`setNumSlot`), so such a loop allocates nothing.
- `Compile.markFastLoops`: the `tick` at the head of a loop becomes `tickF` when every
  instruction from the head to the jump back is one the inner loop runs. Only at `tickF` does
  `vmLoop` call the inner loop. Entering it at every loop head (the first version) made the
  corpus 5 to 14% slower: on a loop whose body calls a function, the entry and exit cost more
  than the few instructions it ran. With the marking, other loops run exactly as before.
- `BUBBLEPOP_VM=nofast` (`HeapOf.vmFastOn`): the inner loop off, for the differential test.

Proved (`JS/VmFastProofs.lean`, `JS/VmFastSteps.lean`, standard axioms only): with the inner
loop off, `vmFast` returns at once and changes nothing (`vmFast_off`), and `tickF` is `tick`
(`vmLoop_tickF_off`); marking only turns a `tick` into `tickF` and keeps the size
(`markAt_cases`, `markFastLoops_size`); the slot write with box reuse is the plain write
(`setNumSlot_eq`, `fastSetSlot_fl`, `fastSetSlot_val`); and for each instruction the inner loop
runs, one step of `vmLoop` with the operands that pass the test is the inner loop's step, one
unit of fuel later (`vmLoop_add`, `vmLoop_jnltK`, `vmLoop_tick`, `vmLoop_getUp_num`,
`vmLoop_getMember_num`, ... 25 theorems). The proofs unfold `vmLoop` by `vmLoop.eq_def`, which
Lean generates in a few seconds. Not mechanised: the induction that strings these steps into
"a run of the inner loop is that many steps of `vmLoop` with the inner loop off", and the step
from there to whole runs, which needs fuel monotonicity (the inner loop uses less fuel than the
steps it stands for; `jit-proof`'s spike). Tested: Test262 (6,301 files) gives the same verdict
list, messages included, with the machine off, region code off, the inner loop off and on; the
corpus and the loops give the same answers in all modes.

Stage C (shapes and inline caches) on the present heap: an object's own properties are a short
key array scanned by pointer first (`PropMap`), so a cache of the slot for a site saves a scan
of a few keys and nothing else, unless "a shape determines the keys" holds, which needs the key
arrays moved out of the objects into a shape table: a change to every property operation of
the evaluator. In sampled profiles of acorn, immutable and pako the property-lookup code
(`fastGet`, `PropMap.scan`, string hashing for big maps, `getOwn`) is 5 to 15% of the samples;
allocation and freeing (`mi_free`, `mi_malloc_small`, `lean_dec_ref_cold`, `lean_del`) 15 to 25%;
`vmLoop`'s own frame 30 to 45%. Go/no-go: inline caches on the present heap, no-go (at most 1.15
times on the corpus); shapes as a heap redesign, only together with word values (the
allocation share), as issue 378 plans; the inner loop, go for loops.

## The `Thunk.pure` repair on `main` (measured 2026-12-04)

Branch `wip/471-repair-on-main`: `main` 8316f7f2d with `a2799322c`, `f5aae8216`, `7a8963546`,
`89c925345` and `58b62c6bc` of `wip/471-jit-next` (no register copy for `x = a op b` and `x++`;
code compiled with `Thunk.pure`, not `Thunk.mk`; record
`docs/designissues/2026-11-30-register-machine-step-cost.md`). Link-time optimisation as the
default (`b5a865208`, `51bf3b9fe`) is not taken. Linux x86-64, 4 vCPU, other agents building.

Checks: `lake build L4Factoidal.JS`, `lake build JSFuelMono` (128 jobs) and `lake build leanjs`
pass. Test262 `test/language`: 5,986 pass, 314 fail, 1 skip (out of 6,301) with the machine on,
off and tier 1 off; each `--list` file is identical to `main`'s. `realworld.py`: 5 ok, 0 not ok
(out of 5) on both, same answers. Gates: hygiene clean (163 `partial def`, baseline 163);
tail-recursion gate and unbuilt-modules gate exit 1 with the same rows as `main` (3 and 30).

User CPU seconds of `leanjs run FILE` (5 runs interleaved, least / median, load average 5.4 to
5.9; realworld inputs at size N):

| Input | `main` | repair |
| --- | --- | --- |
| numeric loop, 20 million iterations | 2.738 / 2.805 | 0.836 / 0.888 |
| `closure_fill.js` | 0.484 / 0.489 | 0.453 / 0.475 |
| lodash (N=1000) | 0.146 / 0.154 | 0.113 / 0.120 |
| acorn (N=1) | 0.236 / 0.240 | 0.213 / 0.220 |
| pako (N=32) | 0.312 / 0.322 | 0.268 / 0.278 |
| marked (N=6) | 0.037 / 0.045 | 0.032 / 0.041 |
| immutable (N=1000) | 0.214 / 0.222 | 0.177 / 0.189 |

Callgrind, machine on (instructions; calls of `lean_mark_mt` and `lean_dec_ref_cold`). Lean
4.33.1 has no `lean_inc_ref_cold`: an increment of a shared object is an inline locked
instruction, and only CPU time shows it.

| Input | instructions `main` / repair | `lean_mark_mt` calls (inclusive instr.) `main` / repair | `lean_dec_ref_cold` calls `main` / repair |
| --- | --- | --- | --- |
| numeric loop, per iteration (n = 1,000,000 less n = 0) | 1,394 / 743 | 1 (1,286) / 0 | 8.0 / 0.0 per iteration |
| `closure_fill.js` | 5,988 M / 5,888 M | 3 / 0 | 13.58 M / 6.28 M |
| lodash | 1,491 M / 1,446 M | 167 / 0 | 5.54 M / 1.41 M |
| acorn | 2,227 M / 2,179 M | 143 / 0 | 5.61 M / 1.77 M |
| pako | 4,069 M / 3,935 M | 77 / 0 | 11.10 M / 3.13 M |
| marked | 415.7 M / 414.7 M | 91 / 2 | 0.45 M / 0.35 M |
| immutable | 2,128 M / 2,003 M | 143 / 0 | 7.26 M / 1.70 M |

Engine start (`valgrind --tool=callgrind realm-decode-bench 1`): 1,111.7 M to 1,197.1 M
instructions (+7.7%), once for each engine (the record gave +8.7% on its branch).
## Loops of functions that the machine does not compile (measured 2026-12-04)

Issue https://github.com/danbri/factoidal-core/issues/1398 (first script turn of the iPhone app
page). A function that `Compile.compileE` refuses at its gate (it makes a closure, its parameters
are not plain, it uses `arguments`) ran all its loops in the evaluator. Now `Resolve.rFunAs`
gives each `for`, `while` and `do ... while` loop of such a function code of its own
(`Resolve.wrapLoops`, `Stmt.compiled`, code from `Compile.compileLoop`), so the loop runs in the
register machine. The rules, in the doc comment of `wrapLoops`: a loop with a `return` at any
depth is not wrapped (the `.compiled` arm answers `.normal`); a function that passes the gate is
not touched (`cS` has no case for `.compiled`); no wrapping in generators, async functions and
derived constructors; the walk goes through blocks and `if` branches only (not into labelled
statements, `switch`, `try`); the loop code is marked `isArrow`, so `vmEnter` takes `ctx.thisV`
(already the function's `this`) with no second coercion. A snapshot writes the plain loop. The
code is made when the script is resolved, not at first use. `leanjs compile-stats` prints the
number of loops wrapped.

Tests: 35 `#guard`s in `JS/RegressionTests.lean` (`vmSame`: machine on and off print the same
expected lines; `loopStats`: functions, compiled, loops wrapped). Test262 (6,301 files): 5,986
pass, 314 fail, 1 skip, before and after, machine on and off; the four `--list` files are
identical. No Test262 file of this set has a loop that is wrapped (`compile-stats` on each file:
0), so Test262 does not test this change. `realworld.py` (lodash, acorn, pako, marked,
immutable; new on, new off, `main` on): 5 ok, 0 not ok (out of 5) for each engine; it wraps 13,
5, 1, 11 and 25 loops. The page's script (`tools/ios/pages/foafnaut-ident-sound-noconv.html`):
26 functions, 19 compiled, 8 loops wrapped.

Instructions (`valgrind --tool=callgrind`, machine on, `leanjs run FILE`, Linux, `main` 8316f7f2d
against this change):

| Input | before | after | change |
| --- | --- | --- | --- |
| `bubblepop_perf/closure_fill.js` (new: the shape of the page's `score`) | 5,988 M | 5,325 M | -11.1% |
| other corpus files (fib ... mixed, 10 files) | | | -0.07% to +0.00% |
| realworld load (size 0): lodash, acorn, pako, marked, immutable | | | +0.17, +0.06, -0.34, +0.53, +0.41% |
| realworld run (size N), same order | | | -0.55, -0.04, -0.04, +0.25, -0.13% |
| `Resolve.script` (inclusive), load, same order | 31.2, 17.2, 12.7, 8.0, 23.5 M | 32.1, 17.4, 12.9, 9.1, 24.8 M | +2.9, +1.6, +1.2, +13.0, +5.4% |

Start cost (the load runs) grows by at most 0.53%, under the 3% limit, so the code stays eager.

Cost of one iteration in a function that defines an inner function (slope between n = 20,000
and 100,000, instructions; loop variable `var i` of the function):

| Loop body | evaluator (before) | machine (after) |
| --- | --- | --- |
| empty | 2,400 | 2,672 (+11%) |
| `a[i] = 1.5` (Float32Array) | 5,638 | 6,366 (+13%) |
| `s = g(s)` (compiled inner function) | 6,773 | 5,873 (-13%) |
| `s += r()` (`r` writes a captured `seed` with `%`) | 11,864 | 11,282 (-5%) |

Finding: the machine is not faster than the evaluator for loops whose variables live in the
environment of the function. Each read of `i` is `getUp` (environment walk, name check, a boxed
number), each write `vmSetUp` (416 instructions an iteration in the empty loop); `vmLoop`'s own
frame is 1,554 instructions for the 9 instructions of the empty loop. The evaluator's tier 1
updates the number in its slot in place. The gain is in calls: a call from the machine to a
compiled function stays in the machine. So the gain on a page depends on the share of calls in
its loops. To make these loops fast, the variables that no closure captures must be registers
(the plan's stage "captured variables by (parents, slot)"), or `getUp`/`setUp` must get the
in-place number path of the inner loop of `wip/jit` (`vmLoop_getUp_num`, `fastSetSlot`).

## Loops of functions that the machine does not compile, on the repair (measured 2026-12-04)

The numbers of the section above were measured on `main` without the `Thunk.pure` repair
(`wip/471-repair-on-main`, 3d06230e7). This section measures the same change on the repair, and
two separate variants, each on its own branch from `wip/1398-loops-on-repair` (1f880449d):

- **E1**: step 1 on the repair (`wip/1398-loops-on-repair`, 0f0837a78 and 1f880449d).
- **V1**: E1, but `wrapLoops` wraps a loop only when its code has a `call` or `new` instruction
  (rule 8 of its doc comment; `wip/1398-loops-rule-call`, 6af24f3e4).
- **V2**: E1, and the `.setUp` arm of `vmLoop` writes a number in a float register into the slot
  with no box (`vmSetUpNum`, `setNumSlot`; `wip/1398-loops-setup-num`, 65abcb19e). `getUp` is
  not changed.

Loop shapes: a function that defines an inner function (so it fails the gate) runs one loop of
n iterations; the loop variable is `let i` (a fresh binding for each iteration) or `var i` (a
variable of the function's environment). Bodies: empty; `a[i] = 1.5` (Float32Array); `s = g(s)`
(compiled inner function); `s += r()` (`r` writes a captured `seed`).

Instructions per iteration (callgrind, machine on, slope between n = 20,000 and 100,000):

| Case | repair | E1 | V1 | V2 |
| --- | --- | --- | --- | --- |
| empty, `let` | 2,379 | 867 | 2,372 | 865 |
| empty, `var` | 2,400 | 2,672 (+11%) | 2,393 | 2,590 (+8%) |
| write, `let` | 5,606 | 4,245 | 5,601 | 4,248 |
| write, `var` | 5,627 | 6,366 (+13%) | 5,622 | 6,289 (+12%) |
| call, `let` | 6,713 | 3,962 | 3,962 | 3,876 |
| call, `var` | 6,672 | 5,768 | 5,768 | 5,602 |
| rand, `let` | 11,598 | 9,203 | 9,203 | 9,042 |
| rand, `var` | 11,556 | 11,008 | 11,008 | 10,767 |
| `closure_fill.js`, whole run | 5,890 M | 5,220 M (-11.4%) | 5,220 M (-11.4%) | 5,172 M (-12.2%) |

User CPU time, seconds, n = 3,000,000, 5 runs interleaved, least and median, load average 4.3
to 7.4 (`closure_fill.js`: one run of the file):

| Case | repair | E1 | V1 | V2 |
| --- | --- | --- | --- | --- |
| empty, `let` | 0.440 / 0.446 | 0.138 / 0.140 | 0.456 / 0.460 | 0.134 / 0.138 |
| empty, `var` | 0.431 / 0.444 | 0.424 / 0.434 | 0.445 / 0.459 | 0.437 / 0.445 |
| write, `let` | 1.112 / 1.130 | 0.811 / 0.817 | 1.139 / 1.154 | 0.838 / 0.897 |
| write, `var` | 1.126 / 1.169 | 1.202 / 1.227 | 1.146 / 1.161 | 1.222 / 1.282 |
| call, `let` | 1.340 / 1.370 | 0.722 / 0.745 | 0.722 / 0.756 | 0.731 / 0.750 |
| call, `var` | 1.326 / 1.347 | 1.028 / 1.039 | 1.002 / 1.052 | 1.031 / 1.035 |
| rand, `let` | 2.467 / 2.515 | 1.806 / 1.826 | 1.831 / 1.858 | 1.794 / 1.838 |
| rand, `var` | 2.419 / 2.450 | 2.141 / 2.144 | 2.160 / 2.173 | 2.136 / 2.159 |
| `closure_fill.js` | 0.443 / 0.459 | 0.373 / 0.383 | 0.378 / 0.390 | 0.378 / 0.379 |

Findings:

- On the repair, E1 gains in every `let` loop (instructions -24% to -64%) and in every loop with
  a call. It loses only in `var` loops with no call: +11% (empty) and +13% (write) in
  instructions; in CPU time the write `var` loop is +5% to +7%, the empty `var` loop is within
  the noise.
- V1 removes both losses (it leaves those loops in the evaluator, -0.3% and -0.1%), but it also
  removes the gains of the `let` loops with no call (empty `let` and write `let` go back to the
  repair's numbers). It keeps every gain of the loops with a call.
- V2 changes little: -0.1% to -3% instructions against E1, and it does not remove the losses
  (empty `var` +8%, write `var` +12% against the repair). The cost of a `var` loop in the machine
  is in `getUp` and `vmSetUp`'s environment walk and name check, not in the box of the written
  number. A path that removes it must keep `var` variables in registers or give `getUp` an
  in-place path too; V2 does neither.
- Checks for V1 and V2: `L4Factoidal.JS.RegressionTests` builds (V1 with 6 `loopStats` counts
  changed for rule 8); V2 also builds `JSFuelMono` (130 jobs). Test262 and `realworld.py` were run
  for step 1 on `main` and are not run again on E1, V1 or V2.

## Rule 8: which loops of such functions are wrapped (V4, measured 2026-12-04)

Branch `wip/1398-loops-rule-up` (V4: c78d9dee5; merged with `origin/main` 01d10aede as
1b327f0dd). Rule 8 of `Resolve.wrapLoops`: a loop is wrapped when its code has a `call` or `new`
instruction, or when the loop declares a `let` or `const` in its head or its body
(`Resolve.hasLexical`: every block depth, `for`, `for ... in`, `for ... of`, `if`, `try`,
`switch`, labelled statements; not inside a nested function). A loop with neither stays in the
evaluator. The rule comes from the measurements below, not from a design. Mechanism: in the
evaluator a `let` or `const` costs a new environment for each iteration, and the machine keeps
those variables in registers; a loop with no such declaration and no call runs in tier 1 with no
environment work, and there the machine's `getUp`/`vmSetUp` walks (environment walk and name
check) cost more than they save. With a call, the machine's gain on the call is larger than that
cost. This rule is a bridge: the lasting fix is that the variables of the function live in
registers (functions that make closures compile, step 3 of issue 1398).

Cases: a function that defines an inner function (so it fails the gate) runs one loop. Columns:
the repair (`wip/471-repair-on-main`, no loop wrapped), E1 (every loop wrapped), V3 (the rejected
line below), V4. Instructions per iteration (callgrind, machine on, `leanjs run FILE`, slope
between n = 20,000 and 100,000; command `valgrind --tool=callgrind --callgrind-out-file=OUT
leanjs run FILE`):

| Case (no call unless named) | repair | E1 | V3 | V4 |
| --- | --- | --- | --- | --- |
| empty, `let i` | 2,379 | 867 | 867 | 867 |
| empty, `var i` | 2,400 | 2,672 | 2,393 | 2,393 |
| write `a[i] = 1.5`, `let i` | 5,606 | 4,245 | 4,245 | 4,245 |
| write, `var i` | 5,627 | 6,366 | 5,622 | 5,622 |
| call `s = g(s)`, `let i` | 6,713 | 3,962 | 3,962 | 3,962 |
| call, `var i` | 6,672 | 5,768 | 5,768 | 5,768 |
| rand `s += r()`, `let i` | 11,598 | 9,203 | 9,203 | 9,203 |
| rand, `var i` | 11,556 | 11,008 | 11,008 | 11,008 |
| sum-let: `let i`, `s += a[i]` (`s` a `var` of the function) | 5,125 | 3,805 | 5,119 | 3,805 |
| read-var: `var i`, `{ let x = a[i] }` | 7,327 | 4,605 | 7,319 | 4,605 |
| read-let: `let i`, `{ let x = a[i] + k }` | 7,998 | 2,994 | 2,994 | 2,994 |
| writelet-var: `var i`, `{ let x = 1; a[i] = 1.5 }` | 9,584 | 6,680 | 9,579 | 6,680 |
| readnolet-var: `var i`, `{ x = a[i] }` | 5,098 | 5,419 | 5,088 | 5,088 |
| `closure_fill.js`, whole run | 5,890 M | 5,220 M | 5,218 M | 5,222 M |

V4 equals E1 on every row where E1 gains, and the repair on the three rows where E1 loses (empty
`var`, write `var`, readnolet-var).

User CPU time, seconds, n = 3,000,000, interleaved runs, least / median (`cpu.py`: `os.wait4`
user time of `leanjs run FILE`):

| Case | runs, load average | repair | E1 | V4 |
| --- | --- | --- | --- | --- |
| write, `var i` | 5, 5.1 to 6.3 | 1.117 / 1.136 | 1.218 / 1.246 | 1.116 / 1.144 |
| empty, `var i` | 9, 4.3 to 4.8 | 0.430 / 0.445 | 0.427 / 0.446 | 0.445 / 0.456 |
| readnolet-var | 9, 4.3 to 4.8 | 0.974 / 0.981 | 0.923 / 0.930 | 1.002 / 1.044 |
| sum-let | 5, 5.0 to 6.5 | 0.988 / 1.002 | 0.687 / 0.708 | 0.680 / 0.684 |
| read-var | 5, 4.9 to 6.3 | 1.477 / 1.514 | 0.782 / 0.804 | 0.781 / 0.788 |
| call, `let i` | 5, 4.8 to 6.3 | 1.338 / 1.366 | 0.714 / 0.733 | 0.727 / 0.787 |
| `closure_fill.js` | 5, 4.8 to 6.1 | 0.439 / 0.474 | 0.381 / 0.384 | 0.371 / 0.385 |

readnolet-var runs the same evaluator path in the repair and V4 binaries (5,098 and 5,088
instructions), but V4 is 3% to 6% slower in CPU time. A cache and branch simulation
(`valgrind --tool=callgrind --cache-sim=yes --branch-sim=yes`, n = 100,000) gives equal D1 misses
(171,637 and 171,697) and LL misses, and 3.71 M against 4.48 M mispredicted conditional branches,
most of the difference in `evalExpr` (0.40 M against 1.39 M), whose source is the same in both:
the probable cause is the placement of the relinked code, not rule 8; it is not checked on the
hardware (no `perf` here). E1 is 5% faster than the repair in CPU time on that row although it
runs 6% more instructions; the rule follows the instruction counts.

Lines not taken, with the case that rejects each:

- V1, wrap only a loop with a call (`wip/1398-loops-rule-call`, 6af24f3e4): loses every gain of
  the `let` loops with no call (empty `let`: 867 back to 2,372 instructions; write `let`: 4,245
  back to 5,601).
- V2, write a number register into an outer slot with no box (`wip/1398-loops-setup-num`,
  65abcb19e): 0.1% to 3% fewer instructions than E1 and the `var` losses stay (write `var` 6,289
  against the repair's 5,627). The cost is in the walk and the name check, not in the box.
- V3, wrap a loop with a call, or with no `setUp` instruction (`wip/1398-loops-rule-up`,
  6c1914b40, the coordinator's first line): sum-let and read-var write a variable of the function
  and gain 26% and 37% in the machine (5,125 to 3,805; 7,327 to 4,605 instructions; CPU 0.988
  to 0.687 s and 1.477 to 0.782 s); V3 leaves both in the evaluator. Do not try this line again.

Checks on V4 (merged tree 1b327f0dd):

- Test262 `test/language` (6,301 files; `leanjs test262 third_party/testing/test262 test/language
  --list OUT`, with `BUBBLEPOP_VM=off` for off): machine on 5,986 pass, 314 fail, 1 skip; machine
  off 5,986 pass, 314 fail, 1 skip. The on and off lists are identical, and each is identical to
  the repair's list in the same mode.
- `realworld.py --only lodash,acorn,pako,marked,immutable --runs 5 V4=... rep=...`: 5 ok, 0 not
  ok (out of 5) for each engine. Run ms (CPU, least of 5, not interleaved, load average 5.5),
  V4 against the repair: lodash 342.3 / 326.4 (+4.9%), acorn 766.8 / 731.3 (+4.9%), pako 859.1 /
  849.1 (+1.2%), marked 81.6 / 88.3 (-7.6%), immutable 672.8 / 693.5 (-3.0%). The same five
  inputs in instructions (callgrind, whole run, V4 against the repair): lodash 1,442.9 / 1,445.6 M
  (-0.19%), acorn 2,178.3 / 2,178.9 M (-0.03%), pako 3,932.8 / 3,934.5 M (-0.05%), marked 415.8 /
  414.7 M (+0.26%), immutable 2,001.1 / 2,003.4 M (-0.12%); interleaved CPU (7 runs, least,
  load average 5.3 to 5.5): lodash 0.126 / 0.116 s, acorn 0.210 / 0.216, pako 0.266 / 0.273,
  marked 0.035 / 0.039, immutable 0.175 / 0.168. The lodash and acorn CPU differences are not in
  the instruction counts and change sign between the two CPU runs (acorn); they are not explained.
- `lake build L4Factoidal.JS L4Factoidal.JS.RegressionTests leanjs`: passes (207 jobs).
  `Interp.lean` is the same as on `main`, so `JSFuelMono` is not built again.
- `lean-hygiene-audit.py`: clean. `lean-tail-recursion-audit.py --gate`: exit 1, one row,
  `L4Factoidal_JS_Main_main` through `Array.qsort` (`JS/Main.lean`, the `compile-stats` reasons
  sort, a line that `main` has too); not checked against a build of `main`.
  `lean-unbuilt-modules.py --gate`: exit 1, the same 30 modules as the `main` list of 2026-12-03.
- `compile-stats`, loops of other functions wrapped (inline scripts of the page): the app page
  `tools/ios/pages/foafnaut-ident-sound-noconv.html` 8 (E1 8, repair 0); Particle Rex
  `labs/demos/foafnaut/pages/particle-rex.html` 16 (E1 16, repair 0). Every loop of these pages
  that E1 wraps has a call or a `let`.

Not tested: turn 1 of the app page in instructions (it needs a lab engine library built with V4);
the phone; `JSFuelMono` on this branch.
