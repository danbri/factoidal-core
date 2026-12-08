# 8 December 2026 — guarded affine mixed-addition branch correspondence

Statement first: #1436 comment 7504307428. Parent #1509 exact head abd2c5873804d21cc03b96ae96c4da9495299381 has 19 successful workflows and 97 actual certificate reports. This candidate adds two development-only theorems, not runtime logic. Unit modular scaling injectivity and existing affine reconstruction relate actual H/T branch tests to canonical affine x/y equality modulo every divisor >1. The T equivalence is conditional on H=0 in the actual guard.

Bounded independent integer models (moduli 2..18) agree on 17068 unit-coordinate cases, 1242 equal x and 1242 equal y, 1840 wrong-exponent witnesses and 5098 nonunit collision controls. Python direct powers versus V8 nested reductions. This is not a native Lean execution test. The existing kernel gate now requires 99 named axiom reports; local Lean and shared build/premerge unavailable. No kernel credit until CI. No runtime performance change, external dependency, release or merge. Full group law and unconditional field primality remain open.

## 8 December — repair

PR #1510 failed the certificate Lean check at the local scale-injectivity call: the inverse hypothesis `hi` was omitted (job https://github.com/danbri/factoidal-core/actions/runs/47976261879/job/147174246141). Pass that existing hypothesis explicitly. The two theorem statements, all guards, production source, test inputs and 99-report gate are unchanged. Fresh local runs of the unchanged Python and Node model scripts both returned `17068,1242,1242,1840,5098`. This is model evidence, not kernel verification. The repaired candidate requires a fresh hosted pass; no proof credit beyond the previously verified 97 until then.
