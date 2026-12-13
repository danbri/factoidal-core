# G1 prime square-root bound (2026-12-07)

Parent #1436; statement before code: https://github.com/danbri/factoidal-core/issues/1436#issuecomment-7482930266. Base #1490 at 20943077902101a43c9e2c1a2d5b26b6c7f23dfc, actual hosted 59 reports passed. Two proposed development-only statements: canonical square roots at prime modulus coincide or sum to the modulus; three roots necessarily coincide in at least one pair. No new proof credit until all 61 reports pass.

Comparator blob e8ebb1de1d9be355ee95d96c522a1302b184c609 matches local git hash-object. Node executed this exact source: 338349 residue pairs, 17415 equal squares, 2094 prime equal-square cases, 7466 composite counterexamples to omitted primality, 5049 root buckets, 555 composite buckets with more than two roots, 25 prime curve count bounds. Independent Python modular pow and Counter enumeration agree on all counts. Small modulus test only, not native Lean execution. Proof blob c8955e531283a807f486fcbed1b01fa67d9658c3; workflow blob ce45686aa37d3fc16991624991e15876643365d1.

Still needed: finite point-count injection, reduction of checked trace to each prime divisor, group laws, order injection, unconditional base-field primality. No production, runtime or dependency changes. Local Lean and shared build dispatch/premerge unavailable; hosted development gate pending. No merge or release.
