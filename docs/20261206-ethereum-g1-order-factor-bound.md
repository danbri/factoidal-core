# G1 order certificate factor-bound bridge — 2026-12-06

Statement first: issue #1436 comment 7460290946. Base #1463 39196b0d6a7ea217b1695ad007544e2aea69aced; 28 retained axiom reports. Three proposed development-only lemmas: combine coprime divisors; choose least nontrivial divisor; derive primality from the conditional prime-divisor factor bound. The final hypothesis F | d-1 for each prime divisor must still be derived from actual witnesses, Fermat and factor assembly. No runtime or dependency change.

Independent V8 test-only model counts: {"combine":1160,"missingCoprime":900,"least":499,"nonminimal":1682,"bound":443,"weakBound":619}. Controls omit coprimality, choose nonminimal divisors and weaken the square bound. Not native Lean tests. Hosted kernel and all 31 actual axiom reports required; no local Lean or shared build access. No claim of primality or integration readiness.
