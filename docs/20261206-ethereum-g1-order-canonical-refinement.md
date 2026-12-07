# G1 subgroup-order certificate: canonical finite permutation (2026-12-06)

Parent #1436, predecessor #1467 at 96b80a63f8ddc63ee0f019aadb03d0ad510a1798. Statement first: https://github.com/danbri/factoidal-core/issues/1436#issuecomment-7463967436.

Three proposed development-only theorems: canonical membership, the actual canonical list permutation and its product identity. The pinned Init List.range', Nodup, Pairwise and Perm lemmas are reused; no new import or runtime change. Proof elaboration and all 43 actual axiom reports must pass in the existing hosted certificate job. No proof credit until then. Prime-modulus product cancellation and final discharge of Fermat remain open.

Independent V8 model results: {"membership":4272,"exponents":294802,"accepted":4958,"permutations":4958,"products":4958,"nonunit":3230,"drop":4958,"dup":4956,"prime":1878,"composite":3080}. Test-only; not native Lean execution. The model checks every modulus 2..90 and multipliers 0..2d-1, including composite moduli, and rejects omitted/duplicated canonical factors. Reproduce with node scripts/check-g1-order-cert-canonical-refinement.mjs from the consensus package. Local Lean, shared build lock and dispatch unavailable; no merge or release.
