# 12 December 2026 — withdrawal admission proof repair

Parent #1648, #1223, #725, #652. Exact failed head c38d74362db2303d6ecb3a571b5cfd85bd47a613; hosted run 49008111369 job 150740428456 failed at the additive proof gate. All four candidate statements reported sorryAx following unsolved goals; no candidate accepted. Native comparison steps skipped. Last passing native checkpoint remains #1647 (739 cases).

The actual goals retain concrete Except bind/map/throw expressions after simp; the invalid-old case retains a subsequent Boolean branch. Repair uses reflexivity after simplification and cases on the next validity Boolean for the invalid-old theorem. Exact reverse substitution reconstructs the previous proof file, including all statements. Proof-only commit 0338f4b5e9b14e6c9b50c85c1eef2d52659c9690, blob 9e85e4d87cbffeb356a46be38a51a359cf1d2fcd. Readback and single-path compare passed. No gate, executable, dependency, fixture or resource-limit changes. Local compiler and shared Mac unavailable; hosted kernel checks and 747 native comparisons remain required, not counted as passed.

Main candidate #1629 cc8a492708b975e1f05e141b8dfc185c6c5e201a still 127 ahead and zero behind main; 22/23 hosted workflows passed, repository corpus recursion failure. Exact-head Linux build, changed-mode premerge and shared coordination not verified. No merge or release.
