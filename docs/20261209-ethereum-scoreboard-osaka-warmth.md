# 2026-12-09 — Historical EELS Osaka initial precompile warmth candidate

Issue #649; base #1566 at 757a04b3845abdc773953ff6371b6bcce0870377. The 9 December full state-test job
https://github.com/danbri/factoidal-core/actions/runs/48287697617/job/148246680230
failed on 398 Osaka cases (the first 200 printed all involve 0x100 and state-root mismatch).
Source `CallTransaction.witnessWorld` had the contiguous warm range 1..0x11 in Osaka
but `Precompiles.active` also dispatched 0x100. A cold first call may charge 2500
extra gas; the state root therefore need not match even with correct verification.

Candidate: warm 0x100 only in Osaka in the actual witness world, preserve the
contiguous range including separately dispatched identity, and keep all other
access-list entries unchanged. Two source-connected theorem candidates and 13
Lean guards. Fresh workflow explicitly requires both axiom reports. No changes
to signature arithmetic, dependencies, fixtures, baseline, or ratchet.

Host finite model: 4100 fork/address comparisons (0..1024), no disagreements
with independently enumerated warm sets; original rule differs once; four
mutants (omit 0x100, warm all forks at 0x100, warm adjacent addresses, omit
identity) disagree in 1, 3, 2, 4 cases respectively. These are model
checks, not Lean execution or kernel evidence.

The pinned earlier result was 24,989 pass, 398 fail, 18,818 unsupported, 31
not-executed (44,236 total). Kernel checks, exact axiom reports, native corpus
regressions, time and before/after results require fresh hosted CI; this
candidate does not establish that all 398 fail cases have this cause.
Current main and #1540 use a separate World.PrecompileSet design but admit
only Shanghai/Cancun at CallTransaction.Fork. This historical runner patch
is not a current-main port or a new conformance claim. No main changes.
