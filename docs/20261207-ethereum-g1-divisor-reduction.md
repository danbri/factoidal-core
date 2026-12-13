# G1 divisor reduction (2026-12-07)

Parent #1494, head d1e8a90336a6bb9025c30aa034d1343fac0665ab, 19/19 core workflows and all 70 actual certificate reports passed, job 146779508603. Statement before code: #1436 comment 7489750589.

Development-only candidate bridge from actual private addF, mulF, subF and gcd-one guards to arithmetic over a divisor d of the concrete modulus. Four candidate theorems. Subtraction is relational, not yet a full canonical-subtraction uniqueness theorem. Neither primality of the modulus nor projective branch preservation, affine normalisation, group law or concrete generator-family construction is established by these statements. No production edits or runtime costs introduced; no new dependencies.

Actual Node 22 and independent Python signed-integer residue model: 333918 operand pairs (including noncanonical operands), 2714 unit checks, no disagreements, 137042 truncated-subtraction mutation witnesses, 808 weak nonzero-guard mutation witnesses, 662 nondivisor counterexamples. Exact Node test blob 6c172b07547e051db6fe4ff0d0ff068ac003c768. Retain 70 reports and require all 74 in the hosted Lean check. Local Lean and shared Mac coordination/premerge/dispatch unavailable; candidate proofs not credited until CI. No merge or release.
