# 6 December 2026: G1 certificate divisor refinement

Tracking #1436 (statement first: issue comment 7457102801). Parent f02a99e43e0829277bff13aed0eb63213b1297c6, 19/19 returned core workflows successful. Development-only: candidate proofs connect the actual witness to residue constraints modulo every divisor greater than one, and show the final factor lower-bound implication. The multiplicative order and prime-factor lower bound remain open. No runtime or dependency changes.

Test-only V8 independent direct-power comparator and exhaustive divisor/factor-bound model: {"cases":19243,"accepted":5168,"divisors":5675,"composite":507,"omitGcd":3660,"omitFermat":21485,"bounds":23374,"admitted":343,"square":11}. Mutations omit the gcd or full exponent condition or weaken the strict square bound. These results are not native Lean execution. Fresh hosted kernel check must retain 18 prior reports and check both new statements. No shared premerge or build dispatch available; no merge or release.
