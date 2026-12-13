# G1 order certificate: Fermat discharge candidate (2026-12-06)

Parent #1469, exact head f20bec9f179dc98e0785540d4079d86b73e10b62, 19/19 core workflows successful. Statement first: https://github.com/danbri/factoidal-core/issues/1436#issuecomment-7464815366.

Proposed development-only proofs: product coprimality from trivial divisors; canonical modular cancellation using gcd and divisibility; the exact OrderCertFermat statement; instantiation of the concrete certificate root. No shipping code changes or dependencies. These statements must not be counted as proved until actual kernel reports pass. 47 exact reports required; existing G1 source blob pin retained.

Independent bounded Python exact factorial/modular pow and V8 iterative residue models agree: 49 moduli, 15 prime products, 984114 coprime comparisons, 96274 noncoprime collisions (negative control), 10108 positive residue-one exponent cases, 2400 prime Fermat implications, 4920 composite counterexamples. These are model comparisons, not native Lean execution. No change to the G1 admission predicate; base field and group-law refinement remain outstanding.

Shared Linux/web build and queue selection for #1424 remain separate and are not waived. Local pinned Lean compiler and shared coordination are unavailable.
