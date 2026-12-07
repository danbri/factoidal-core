# G1 field exponentiation refinement (6 December 2026)

Issue #1436; development successor of #1470, source pin 3dac9218ee3da0a2d4b6a79d1ef92fa26d690402.
The actual G1PublicKey.lean blob remains c046f6d470909b6b65f90d3eebd16eb9fb435806.
The fixed-fuel field loop used by recover is related to the already checked certificate loop.
Proposed statements: zero exponent identity, equivalence for every fuel, canonical mathematical
residue for sufficient fuel, and exact recovery exponent/fuel instance. No claim of square-root
completeness, base-field primality or group correctness. No protocol or runtime dependency changes.

Independent Python standard-library pow comparison: 3,200 cases including 660 zero exponents,
550 discrepancies after truncating fuel, 9 exact recovery exponent boundary bases.
V8/Node model and kernel/axiom gate must run on the published head before any proof credit.
No native Lean execution is claimed. No shared build or merge gate waiver.
