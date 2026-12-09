# Retained Osaka warmth proof repair — 2026-12-09

Parent: #649, #1569; source base `0f3c81571ee287af6e8316aadb22b56f34f72166`.

The full four-fork scoreboard passed, but nine of 18 observed workflows failed. The seed job https://github.com/danbri/factoidal-core/actions/runs/48298454395/job/148284004796 reports an application type mismatch at TransactionListProofs.lean:41:72 and `sorryAx` from failed elaboration, not accepted evidence. Identity, precompile and other library build jobs also fail. The exact source-level defect is the old contiguous-only formula in `witnessWorld_fresh_warmth`.

The replacement states the full explicit fork set with the Osaka 0x100 contribution, retaining both equalities and the rfl proof candidate. Source-only commit `07d3644cc988740c9fa9f98ff188bc2cdca9bb2a`, proof blob `025a6ef500f4ce5319402d59366b7be076a9b3d5`; no executable code changes. Checked unique targeted source replacement and 8,200 finite host formula comparisons against enumerated sets (four forks, 0..1024 addresses, external warmth true/false); old formula disagrees once. These are not Lean evidence. The kernel build and actual axiom report must be observed before recording new evidence. No local Lean or checkout available.

The existing active ledger is deliberately not repinned before the new theorem has actual axiom evidence. Witness job https://github.com/danbri/factoidal-core/actions/runs/48298454497/job/148284005095 independently detects stale CallTransaction blob. Retained historical claim statements and source pins need reconciliation after actual checks. Host policy ratchet and missing ancestor web release are separate observed failures; do not waive either. No runtime changes, dependency changes, release, main merge or current-main port.
