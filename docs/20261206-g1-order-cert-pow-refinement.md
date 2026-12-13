# 2026-12-06 G1 certificate modular exponentiation refinement

Tracking https://github.com/danbri/factoidal-core/issues/1436. Exact parent a9c98876927b7f02113def23b300773558959520 (#1453), 19/19 returned core PR workflows successful. Actual G1 blob c046f6d470909b6b65f90d3eebd16eb9fb435806 unchanged. Model and obligations recorded before code in issue comment 7455498115.

The proposed two statements refine the certificate's actual early-exit modular power loop for arbitrary positive modulus, canonical accumulator and sufficient fuel; they specialise to the actual Boolean witness residue/gcd check. No proof of Pocklington's criterion or leaf-check completeness yet. Development-only source, no protocol or runtime change.

Actual V8 model test: 21,336 small comparisons against direct integer power and independent MSB-first oracle; 504 full-width comparisons; 5,199 inverted-bit discrepancies, 2,595 incorrect early-exit discrepancies, 48 insufficient-fuel discrepancies, three noncanonical accumulator controls. These are not native Lean execution. Retain the existing 12-node certificate, 63 mutation controls and 13 checked arithmetic reports; fresh kernel check requires all 15 certificate reports. No local Lean, shared build dispatch or subagent available. No dependency, release, merge or gate waiver.
