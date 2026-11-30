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

So on `main` a register-machine step takes about 1.9 times as long as before `a834b9d38`.

Repair: the code is compiled when the function is resolved or decoded again, with `Thunk.pure`,
which the runtime does not mark. Code decoded with the realm is then part of the closed value
`LeanJS.prepare`. Cost: the compile work at realm decode that `a834b9d38` had removed (875 to 794
million instructions of the decode, measured then).

Rule for later work: a value that the register machine reads at each step must not come from a
forced `Thunk.mk` (or anything else the runtime marks as shared). Measure CPU time as well as
instructions when a change touches how a hot object is made.

## 5. What is left in a step

The 41-instruction head and the operand handling are the cost of the present representation:
`Instr` operands are `Nat` fields (an object pointer each, with reference count tests), `pc` and
`bp` are `Nat` arguments, and `vmLoop` is one large function whose arguments are kept on the stack.
Candidates, each to be measured with the same loop and the corpus:

- `UInt32` operand fields in `Instr` (stored in the constructor's scalar area, no reference count
  tests). Estimate from the `move` arm: about 8 to 12 instructions per step.
- Skip the write of the `.fl` marker when the destination register already holds it.
- Fewer steps: a `tick` per loop iteration is a whole step; a compare-and-jump with the loop
  increment fused would remove one more.
