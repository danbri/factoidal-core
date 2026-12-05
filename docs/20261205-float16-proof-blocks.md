# Float16 exhaustive proof check in bounded blocks

## Statement and plan recorded before the proof change

The existing theorem to preserve is
`L4Factoidal.Prim.Float16.roundTrip_all` in
`formal/lean4/L4Factoidal/Prim/Float16.lean`:

```lean
theorem roundTrip_all :
    (List.range 64).all (fun b => roundTripRange (b * 1024) 1024) = true
```

It says that every non-NaN binary16 bit pattern, across all 65,536 patterns,
survives `ofDoubleBits (toDoubleBits h)` exactly. The existing Boolean test
exempts NaNs. The statement does not establish the Lean runtime's floating
point conversions or correct rounding for arbitrary binary64 inputs that
are not exactly representable as binary16.

The repair will preserve the exact statement, every executable definition,
the existing `nan_all` statement and proof, and all executable guards. It
will check the existing 64 blocks as separate kernel-checked declarations
and compose those declarations without reevaluating the complete range in
one kernel reduction. For each literal block index `b` from 0 through 63,
the intended helper statement is
`roundTripRange (b * 1024) 1024 = true`, with no hypotheses. These helpers
are closed finite checks, not additional general theorems.

This follows a reproducible build failure in the unchanged proof: the
isolated check was killed after approximately 26 seconds at 4,556,616 KiB
peak child RSS while Lake retained approximately 0.81 GiB. That baseline
was measured by the parallel build audit, not by this proof worker. The
repair will run directly through the pinned Lean executable, with one
worker, 16 MiB thread stacks and a 4 GiB address-space limit.

The repository's `local-lean-rules` and `theorem-pipeline` instructions and
the live [pipeline issue 513](https://github.com/danbri/factoidal-core/issues/513)
were read before implementation. The lemma index found only the existing
`roundTripRange` definition and `roundTrip_all` theorem. This is a proof
checking resource repair, with no change to a published theorem's scope,
no new runtime fast path, and no claim to close the pipeline's broader
bounded-responsiveness obligation. No external issue was posted.

## Validation

The source change introduces 64 private closed lemmas,
`roundTrip_block00` through `roundTrip_block63`, each checked with
`decide +kernel`. The public proof rewrites the finite list using those
already checked lemmas. It neither unfolds all 65,536 computations in one
reduction nor adds a trusted evaluator.

The helper declarations and the aggregate proof are inside a section with
`set_option Elab.async false`. It ends before `nan_all` and the guards.
This serialises construction of the finite blocks during an ordinary Lake
build. Without that local option the explicit single-worker command passed,
but an ordinary Lake check failed during parallel declaration creation.
The local option changes elaboration concurrency, not definitions, theorem
statements, proof terms or the kernel's trust rules.

Checked on the working tree based on commit
`73f4e931e7b18c74e8c0e411720fc49a73fcbc49`, using Lean 4.33.1, compiler
commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The final checked
`Float16.lean` SHA-256, including the section-scoped elaboration option, is
`efc20c6999a44ea3685ab0a3929d97ee8b5a31614b48176e095024b1a73f0e51`.
The first direct checks below preceded that option and used source SHA-256
`dcc076be1cb3f6cf662783e4ed282b50a6ce402e084f9d6dee94d04f25c81cbe`;
the final ordinary Lake check and imported axiom report use the final hash.

| Check | Wall time | Peak child RSS | Result |
| --- | ---: | ---: | --- |
| Positive and negative subnormal block probes | 2.22 s | 614,036 KiB | Passed; both axiom-free |
| Complete source plus 66 axiom reports | 41.69 s | 656,820 KiB | Passed; every report axiom-free |
| Exact production module, before local option, with Lake setup and `.olean`, `.ilean`, C outputs | 42.23 s | 666,392 KiB | Passed without warnings |
| Import that freshly compiled production module and print both public axiom sets | 0.24 s | 478,712 KiB | Passed; both axiom-free |
| Final source: ordinary `lake build L4Factoidal.Prim.Float16` | 44.77 s | 846,772 KiB, including Lake | Passed; two jobs successful |
| Final source: import the Lake-compiled module and print both public axiom sets | 0.26 s including wrapper | Not separately recorded | Passed; both axiom-free |

These are individual bounded runs, not a throughput distribution. Each
Lean child had a hard 4 GiB address-space cap and 16 MiB thread stacks.
The direct checks used one worker and a 180-second deadline or shorter.
The ordinary Lake check used `LEAN_NUM_THREADS=2`, with no command-line
worker or elaboration override; it created the valid Lake trace/cache entry
for this source. Its peak child RSS, including Lake, was approximately
0.81 GiB. The successful direct production check peaked at approximately
0.64 GiB resident memory. The earlier
unchanged proof failed at approximately 4.35 GiB resident memory, plus its
Lake parent; it supplies no successful baseline completion time from which
to claim a speedup. The observed memory use is a measurement, not a proved
bound on Lean's implementation.

The direct production invocation was run with `formal/lean4/` as the working
directory, while holding `/tmp/factoidal-lean-build.lock`. A Python runner
set `resource.RLIMIT_AS` to `(4294967296, 4294967296)`, set
`LEAN_STACK_SIZE_KB=16384`, removed `LEAN_MAIN_USE_THREAD`, and recorded
`resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss`. Its Lean command
was:

```sh
/home/agent/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean \
  -j1 -s16384 -DElab.async=false -M4096 \
  L4Factoidal/Prim/Float16.lean \
  -o .lake/build/lib/lean/L4Factoidal/Prim/Float16.olean \
  -i .lake/build/lib/lean/L4Factoidal/Prim/Float16.ilean \
  -c .lake/build/ir/L4Factoidal/Prim/Float16.c \
  --setup .lake/build/ir/L4Factoidal/Prim/Float16.setup.json
```

The final ordinary Lake check was run by the parallel build audit with
`formal/lean4/` as its explicit working directory, through the shared build
slot at priority 5, using the configured native build environment and
repository cache:

```sh
ulimit -v 4194304
export LEAN_STACK_SIZE_KB=16384 LEAN_NUM_THREADS=2
lake build L4Factoidal.Prim.Float16
```

`LEAN_PATH` for the import audits named this checkout's
`.lake/build/lib/lean`. The final audit imported the newly Lake-compiled
`L4Factoidal.Prim.Float16`, not another checkout's compiled module. It
recorded the final source hash and this actual output:

```text
'L4Factoidal.Prim.Float16.roundTrip_all' does not depend on any axioms
'L4Factoidal.Prim.Float16.nan_all' does not depend on any axioms
```

Before the production invocation, a copy of the complete changed source
with added `#print axioms` commands also checked all 64 private block
declarations and both public theorems: 66 reports, each with no axioms.
That copy differs only by the print commands and its temporary module name;
the production check above is the evidence for the actual source path.

The byte comparisons against the stated base commit returned:

```text
definitions_byte_identical True
nan_theorem_and_guards_byte_identical True
roundTrip_all_statement_identical True
guards 9
```

The helper declaration indices were also checked as the complete ordered
list from 0 through 63, with no duplicate or omitted block.

All nine original executable guards passed during both complete checks.
They test runtime Float conversions and rounding examples; they are not
additional proofs about the runtime. The 64 block statements and their
composition preserve the original complete finite domain, including the
same NaN exemption.

`python3 -I tools/lean-hygiene-audit.py --build-log <full-block-check.log>`
scanned 2,438 formal Lean files and read all 66 axiom reports. It returned
clean: zero banned proof escapes, with the existing `partial def` count
unchanged at 163. `git diff --check` also passed. No heartbeat, recursion
or trust setting was increased in source.

This check establishes the unchanged finite round-trip statement in the
Lean kernel. It does not establish a whole-engine build, mobile packaging,
device rendering performance, or new runtime numerical behaviour. Those
remain the surrounding browser branch's separate validation work.
