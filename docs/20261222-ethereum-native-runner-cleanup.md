# 22 December 2026 — native test process cleanup

Scope: https://github.com/danbri/factoidal-core/issues/1219#issuecomment-7971130550 .
Successor to test-only PR #1712 at 52fc7ce880cf5e45090dc82b52b4f6071ac3c4de, not a competing integration candidate. No changes to Lean, protocol, toolchain, dependencies, runtime linkage, native comparison inputs or existing gates.

The previous runner reaped the leader before cleanup; descendants that closed both output pipes could survive. Keep the leader unreaped via POSIX waitid(WNOWAIT), kill the owned group before reaping on success and failure, and retain expected exit and input/output checks. Unsupported hosts refuse; deliberately detached groups are outside this containment. The digest checks are not an adversarial filesystem sandbox.

Fresh isolated Linux mock checks: baseline blob 90b9efc1bb0886b829feacf70426ceefafeac883 reproduced three surviving descendants; repaired blob 8b69525bc48a5247bb48f6f0a6d7128a113df9d7 had zero survivors and all four targeted scenarios passed. Retained mock suite: four positive and 23 negative controls passed in a separate complete invocation; one earlier combined invocation timed out and is excluded. No fresh native Lean executions or theorem checks. Mock results must never count as protocol results.

Test blobs: test_group_cleanup.py daa26296e40b2e771a30a4899bab373c6ba910ed; test_pinned_process.py 0f2cb55fc6beed4cb2e219a407291464bb0c6667. Reproduce in formal/lean4/evm-cleanroom/scripts/witness with python3 test_group_cleanup.py pinned_process and python3 test_pinned_process.py. The workflow retains native checks and records mock results separately. Shared Mac coordination and exact-head Linux/premerge are unavailable; no external dispatch, merge or release.
