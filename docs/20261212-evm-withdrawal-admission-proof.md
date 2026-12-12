# 12 December 2026 — executable withdrawal admission

Parent #1223, #725, #652; base #1647 b918597eba4ca1ca393aa5dfc083202f1b08fa6d. Hosted job 150718555954 (run 49001335910) passed all steps at test-merge c6b72715ffbb0fe13fa5d82e16e4cff90696cab8; compare against base has no changed files. 739/739 native serialized cases, 3460 rejected comparator mutations, 10 process controls, 20 actual signed-admission axiom reports (propext, Quot.sound). Native binary SHA256 0e4b12272c3aa8a7eb51ad30ce1951cdea0ce953d76d2174118d4756ebecfd7b.

## Model and obligations

See #1223 comments 7657093846 and 7657112366 before code. JointCommitments.lean blob cab0228bdf8687bec7169b44efdd496c16eb477d supplies actual creditOne and settleWithdrawals. The four new conditional theorems in WithdrawalAdmissionProofs concern missing recipient, invalid old record, invalid next record, exact successful mapped credit and reset-list update. They do not establish authenticated witness completeness, uniqueness, consensus validity or normative protocol refinement. The new proof module is not imported by runtime code. The existing hosted workflow now checks its four actual axiom reports; no prior gate removed.

Eight new full serialized block cases, only two baseline ordering configurations: sixteen withdrawals to a proven absent account (zero address), same header with witness omitted, a correct withdrawal trie but incorrect state commitment, seventeen-record wire refusal. Independent test-only trie oracle builds the absence proof and resulting account proof. Sum 1..16 Gwei = 136000000000 Wei. Expected total native cases 747. No transaction bytes or execution semantics changed.

## Source and verification

New proof blob 5ef61b582dc25bf1f719f80135a1859e72e950d3, test blob de9c38bab00f261f643d7ceaebb8af128a8953bd, workflow blob eb7b2df67783134903c3cbd727acc4149558e044. Exact readback, new JS block syntax, arithmetic, reversible insertion and all four theorem/print/gate name checks pass; workflow equals previous byte-for-byte after removing additive check. Local Lean/lake unavailable; no new theorem kernel check or native regression pass claimed until hosted execution. No new dependencies, runtime proof search, gate waiver, release or merge.

Main integration #1629 remains 127 ahead, 0 behind, 22/23 workflows successful; failed pre-existing mathematical recursion audit, exact-head Linux build, changed-mode premerge and shared coordination outstanding. Shared Mac log and subagent unavailable; no production source claim on other workers. Full client acceptance remains open.
