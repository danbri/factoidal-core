# 6 December 2026: G1 order certificate leaf refinement

Tracking #1436, exact parent 510c69a586c7df081a9fda184dcda1b83fee3256. Development only: the actual leaf checker is related to absence of proper divisors and to the divisor property for all four certificate leaves. The three proposed statements require a fresh kernel check and actual axiom audit alongside the previous 15 reports. No runtime or dependency changes.

Test-only V8 independent model: {"cases":1025,"primes":172,"lower":2,"even":9,"square":11,"last":0,"actualLeaves":4}. Removing the final range element is an equivalent mutation (q-1 cannot be a proper divisor >=2); the strict square-root bound is a non-equivalent boundary control and detects prime squares. This is not native Lean differential evidence. No claim of general Pocklington soundness or root primality. Shared coordination and local Lean unavailable; no merge or build-gate waiver.
