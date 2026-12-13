# G1 divisor inverse existence — 7 December 2026

Parent #1503, 12d916c85aff9d2b0ae58bde51215b38eb3de0a6. 19/19 workflows green; kernel job 147054091216 reports 90 actual certificate statements. Statement-first issue #1436 comment 7500110634.

Two development-only candidate statements: prove a canonical inverse exists for a coprime factor by injecting the d canonical inputs into d-1 outputs if 1 were missing, then instantiate the result with the actual guarded finite trace's Z and any divisor d>1. Reuses the already checked finite injection and coprime cancellation theorems; no new import, dependency, runtime code or compiler changes. Does not establish affine normalization or the group law.

Independent local Python exhaustive inverse enumeration and V8 extended Euclid/residue map checks: 8,255 pairs over moduli 2..128, 5,021 units, 3,234 nonunit negative controls, no mismatch. These are bounded model checks, not Lean execution or proof. Hosted CI must verify the two additional statements and all retained 90 reports. Local Lean, shared worktree coordination and build dispatch unavailable. No native performance claim or release.
