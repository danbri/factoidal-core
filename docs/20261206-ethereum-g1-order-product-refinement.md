# 2026-12-06 — finite product refinement for the G1 order certificate

Parent #1436; statement before source: https://github.com/danbri/factoidal-core/issues/1436#issuecomment-7463002085.
Base 885eb15fa0a64f1fcc6e264642cd74082f7b0004 (#1466, 19/19 completed core workflows). G1PublicKey blob c046f6d470909b6b65f90d3eebd16eb9fb435806; Lean 4.33.1 unchanged.

Three proposed development theorems in scripts/g1-order-cert-product-refinement.lean.txt: product permutation, mapped product and conditional permutation product. Kernel gate must return all 40 actual reports (37 retained), no extra axioms. Nothing is yet claimed for the new proofs before CI. Product uses exact Nat multiplication; development proof only, not a runtime algorithm. No new implementation dependencies or changed protocol path.

Python standard library exact product / modular fold, and independent V8 BigInt exact product model: 341 lists, 682 permutation checks, 49,104 mapped product comparisons, 7,488 accepted permutation implications, 6,563 wrong-exponent and 11,290 dropped-factor discrepancies. 8,255 canonical residue-set checks, 5,021 permutations and conditional product conclusions. Includes modulus zero (Lean convention), one, composite moduli, empty list, zero entries and duplicates. Reproduce the V8 model with node scripts/check-g1-order-cert-product-refinement.mjs from the consensus package. These are model checks, not native Lean execution.

Still open: show the actual nonzero canonical residue enumeration is a List.Perm under modular multiplication using the earlier inverse-action result; cancel its product modulo a prime; discharge the Fermat assumption in the conditional root theorem. Base-field primality and curve group laws still separate. No production timing change, no shared Mac coordination or exact shared build/premerge access, no merge or release.
