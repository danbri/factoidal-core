# G1 order certificate: period divisibility (6 December 2026)

Parent b00522be2cd35b07eac6a2f2c3f9137d48b0f9f1; issue #1436. Development-only proposed Lean statements: multiples of a period retain residue one; the least positive period divides every exponent with residue one; the actual witness implies divisibility of the full exponent and nondivisibility of the reduced exponent. No order existence, Fermat/Lagrange, prime-power accumulation, primality or group-law claim.

Local V8 test-only model results: {"periods":1259,"exponents":109391,"witnessDivisors":19712,"nonminimal":1259,"wrongOrder":23028}. Includes nonminimal and wrong-order negative controls. Not native Lean execution. Kernel and 23 actual axiom reports required in hosted CI; not yet observed. G1PublicKey.lean unchanged, no new package dependency or production change. Shared premerge/build/coordination unavailable.
