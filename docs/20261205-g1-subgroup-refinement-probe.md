# G1 subgroup refinement probe — 5 December 2026

Issue #1436, parent #725. Test-only, no change to production Lean or landing candidates.
Source baseline: main 73ff37dea4a803b937bdfbfb84ea6f49ad49c8d3,
G1PublicKey.lean blob c046f6d470909b6b65f90d3eebd16eb9fb435806.
The point arithmetic also matches #1434's G1 blob a6322101021b55d13930e0b5771ebe226c3b735e.

Run from repository root: `python3 -I formal/lean4/ethereum-consensus/scripts/probe-g1-subgroup-refinement.py`.
The script was run with Python 3 standard library arithmetic in an isolated container;
tested script SHA256 681d2462861b1ba723c51020c14b69ad0e09bd3cc10ea161033fd5891ac3c0f8,
git blob 1e2b9356d043a5b8fb34a3a47d8b0e2c194218b2.

- 260 finite on-curve inputs; 130 subgroup, 130 non-subgroup; zero mismatches.
- 520 normalised scalar-multiplication comparisons against separate affine arithmetic;
  780 projective-scale comparisons (three scales per input).
- Wrong Y cross-product exponent (Z squared rather than cubed) causes 390 mismatches;
  explicit identity rejection control passes. No generated short-scalar result at infinity.
- Row SHA256 126ff6483572ea8fb3cb6ba583b8938f45c1e04efc2bda3ce911ea7b0672a687.
- Projective scalar-loop-only timings: 0.694767 s old, 0.249539 s candidate
  over the same 260 points; not Lean timings or an end-to-end aggregate benchmark.
- Full r−1 factorisation checked by integer multiplication and trial division
  of the twelve distinct factors; Lucas certificate witness 7 verified.
  r = x^4 − x² + 1, beta² + beta + 1 = 0 mod p, r² exceeds the Hasse bound.
  The generator is on curve, finite, killed by r, and satisfies the chosen eigenvalue.

Mathematical refinement route (not a Lean proof): assuming the specified finite field,
elliptic-curve group laws, Hasse bound and Lucas primality theorem, the checked
certificate gives prime r. Since r² > #E(Fp), the r-torsion subgroup has dimension
at most one over F_r; the checked generator gives dimension exactly one.
The eigenvalue relation on that generator extends to every r-torsion point by
the homomorphism property of phi. In the other direction, phi(P) = -[x²]P and
phi²+phi+1=0 imply [x^4-x²+1]P=O. For a finite canonical point Q, compare the
Jacobian result S=[x²]Q using Z != 0, X=beta*Q.x*Z² and Y=-Q.y*Z³ mod p.
These are separate group, field and representation obligations; the numerical
checks do not prove the existing Lean double/addMixed or scalar loops refine
the mathematical group law. The p-primality and Hasse/group facts still need
formal justification. Keep the order predicate on the actual admission path
until the candidate refinement and native differential gates pass.

No local Lean or Git network transport, no shared Mac coordination log or
dispatch access. No theorem/axiom claim, new external dependency, runtime
fallback, protocol change, merge or release.
