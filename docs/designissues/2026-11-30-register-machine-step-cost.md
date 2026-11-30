# BubblePopJS register machine: what one step costs, and fewer steps per loop (issue 471, 2026-11-30)

Issue: https://github.com/danbri/factoidal-core/issues/471 (BubblePopJS JIT; goal "performant
JIT JS improving our ux"). Order of work: CLAUDE.md, "BubblePopJS JIT: order after tier 2", item 2
(cheaper register-machine steps). Branch: `wip/471-jit-next` (owner, 2026-11-30, relayed by the
coordinator: work on this issue continues in branches).

## 1. Where a step's instructions go

Workload: `function f(n) { var s = 0; for (var i = 0; i < n; i++) { s = s + i; } return s }` with
`n = 100000`, less the same script with `n = 0`. `valgrind --tool=callgrind --dump-instr=yes` on
`leanjs` (Linux x86-64), cost per machine-code address, divided by the 100,000 iterations.

- Every instruction of the loop's cost is inside `vmLoop` (its specialised copy): no call, no
  allocation, no reference count that goes to zero.
- 9 register-machine instructions ran per iteration (the dispatch head ran 9 times).
- The dispatch head (fuel test and decrement, the instruction read from `code.instrs` with its
  reference count, the switch on the constructor tag, reloading `code`'s fields from the stack)
  is about 41 machine instructions per step.
- A `move` arm is about 60 more: the reference counts of the two `Nat` fields and of the
  instruction, `bp + src` and `bp + dst` (`lean_nat_add` with its scalar tests), the read of the
  source register, the writes to both register arrays (bounds and exclusive tests).

The loop compiled to `tick`, `jnlt i n`, `add t s i`, `move s t`, `move one i`, `inc nv old one`,
`move i nv`, `move t old`, `jmp`. Four of the nine are copies.

## 2. Change: no copy for `x = a op b` and `x++` on a local (`Compile.lean`)

- A statement `x = a op b` (any binary operator but `in`) with `x` a mutable, initialised local
  register: the operator's instruction writes `x`'s register. `operand` reads each operand into
  its own register first, and copies one that the other operand writes; the instruction writes
  its destination only once it has the result, so a throw (for example from `valueOf`) leaves `x`
  unchanged, as in the evaluator.
- A statement `x++` or `x--` (and a `for` loop's update, now compiled as a statement): one
  `inc x old x`, with the old value in a temporary that nothing reads. `inc` reads its source
  before it writes either register.

The loop above is now `tick`, `jnlt`, `add s s i`, `inc i old i`, `jmp`: 5 steps.

The register machine (`vmLoop`) does not change, so the fuel-monotonicity and tier proofs do not
change. Regression scripts: `JS/RegressionTests.lean`, register machine on and off, lines from
Node 22 (an operand that the other operand writes, a throw from `valueOf`, `'5'++`, BigInt
`++`/`--`).

## 3. Measurements

`leanjs` built from the branch with link-time optimisation on (the branch's default), before =
`b5a865208`, after = `a2799322c`; the only difference is `Compile.lean`.

The loop above: 1,402 to 794 instructions per iteration (-43%).

Corpus (`realworld.py` libraries at size N), callgrind instructions:

| Library | before | after | change |
|---|---|---|---|
| acorn (N=1) | 2,114,277,944 | 2,111,650,301 | -0.12% |
| immutable (N=1000) | 2,034,692,489 | 1,968,894,268 | -3.23% |
| lodash (N=1000) | 1,422,348,051 | 1,422,657,876 | +0.02% |
| marked (N=6) | 387,953,304 | 387,644,656 | -0.08% |
| pako (N=32) | 3,899,390,219 | 3,857,332,562 | -1.08% |

Same result line from every library. Test262 `test/language`: 5,986 pass, 314 fail, 1 skip, with
the register machine on, off (`BUBBLEPOP_VM=off`) and tier 1 off (`BUBBLEPOP_TIER1=off`); the three
verdict lists are byte-identical to `main`'s.

Libraries gain little: most of their functions make closures or use `try`, `for-of` or regular
expression literals, and run in the evaluator (Particle Rex: 51 of 223 functions, record
`2026-11-27-bubblepopjs-page-time-and-call-path.md`).

## 4. Defect found: the lazy compile of 2026-11-27 made each step atomic

`a834b9d38` (engine start) made `FunInfo.code` a `Thunk.mk`: a function's code is compiled at its
first call. The Lean runtime marks the value of a forced thunk as shared between threads
(`lean_thunk_get_core` in `src/runtime/object.cpp` of Lean 4.33.1 calls `mark_mt` on the result).
Every object of the compiled `Code`, each `Instr` included, then has a negative reference count,
and `code.instrs[pc]!` in `vmLoop` increments and decrements it with locked (atomic)
instructions at every step.

Callgrind counts a locked instruction as one instruction, so the instruction counts of
2026-11-27 did not show it (the loop above: 1,299 instructions per iteration before, 1,402 after).
The profile of this record shows it as 4 calls of `lean_dec_ref_cold` per iteration (the path for
an object shared between threads). CPU time (user, 20 million iterations, three interleaved runs,
4-vCPU VM with a build running):

| `leanjs` | instructions per iteration | user CPU, s |
|---|---|---|
| before `a834b9d38` (2026-11-27 04:11 build) | 1,299 | 1.85, 1.84, 2.16 |
| `main` `92fc7ebec` (has `a834b9d38`) | 1,402 | 3.41, 3.64, 3.56 |
| branch, compiler change of section 2 | 794 | 1.72, 1.75, 2.07 |
| branch, with the repair below (`89c925345`), idle machine, 5 runs | 743 | 1.05 to 1.22, median 1.10 |

The same 5-run set on the idle machine gave `main` 3.34 to 3.75 s (median 3.50) and the branch
before the repair 1.71 to 1.95 s (median 1.79).

So on `main` a register-machine step takes about 1.9 times as long as before `a834b9d38`.

Repair (`89c925345`): the code is compiled when the function is resolved or decoded again, with
`Thunk.pure` (`lean_thunk_pure` sets a single-thread header and marks nothing). Code decoded with
the realm is then part of the closed value `LeanJS.prepare`.

- Cost, engine start (`realm-decode-bench 1`, module start and realm decode): 988,432,825 to
  1,074,330,247 instructions (+8.7%), once for each engine.
- Corpus, user CPU of `leanjs run` (least of 5 interleaved), branch with the repair against `main`:
  acorn 0.886, immutable 0.780, lodash 0.740, marked 0.818, pako 0.721.
- Corpus instructions, branch with the repair against `main` without LTO (LTO, section 2 and the
  repair together): acorn -7.4%, immutable -10.5%, lodash -8.0%, marked -6.9%, pako -7.6%. Same
  answers.
- Test262 `test/language`: identical lists with the machine on, off and tier 1 off.

Rule for later work: a value that the register machine reads at each step must not come from a
forced `Thunk.mk` (or anything else the runtime marks as shared). Measure CPU time as well as
instructions when a change touches how a hot object is made.

## 5. Pages on the Linux rig

Engines built here with `build-web-render.sh --native`: `a834b9d38` (the JavaScript engine of
`main`, which has not changed it since), branch `f5aae8216` (compiler change, lazy compile) and
branch `89c925345` (compiler change and the repair). Host `run_html.ts` of `89c925345` for all
three, `--watch-sweep 8 --perf-summary --engine-mode tasks`, 7 interleaved rounds, idle machine.

| | `a834b9d38` | `f5aae8216` | `89c925345` |
|---|---|---|---|
| Particle Rex timer turn p50, median of 7, ms | 26.3 | 26.8 | 26.5 |
| Particle Rex timer turn p95, median, ms | 41.6 | 41.3 | 42.0 |
| Particle Rex start turn, median (min to max), ms | 491.6 (428.8 to 587.9) | 483.4 (445.9 to 587.3) | 534.7 (486.5 to 624.2) |
| spinal-tap-sparql start turn, ms | 240.5 (214.1 to 297.6) | 242.6 (229.5 to 261.2) | 242.0 (222.3 to 320.1) |
| foaf-explorer start turn, ms | 127.2 (121.9 to 181.7) | 146.3 (129.9 to 160.0) | 146.2 (139.2 to 190.3) |

No change that this method can see. Particle Rex's timer turns are mostly canvas calls to the
host and functions that run in the evaluator (record of 2026-11-27); the register machine is a
small part of them. The page result of the repair is therefore its absence of cost: the start
turns stay inside the spread.

## 6. What is left in a step

The 41-instruction head and the operand handling are the cost of the present representation:
`Instr` operands are `Nat` fields (an object pointer each, with reference count tests), `pc` and
`bp` are `Nat` arguments, and `vmLoop` is one large function whose arguments are kept on the stack.
Candidates, each to be measured with the same loop and the corpus:

- `UInt32` operand fields in `Instr` (stored in the constructor's scalar area, no reference count
  tests). Estimate from the `move` arm: about 8 to 12 instructions per step.
- Skip the write of the `.fl` marker when the destination register already holds it.
- Fewer steps: a `tick` per loop iteration is a whole step; a compare-and-jump with the loop
  increment fused would remove one more.
