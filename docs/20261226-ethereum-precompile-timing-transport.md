# 26 December 2026 — precompile timing transport qualification

Tracking: #1085, comment 8099600806; follow-up to comment 8091340311. Parent main 7e814731cd8b4588322f1d1a0fb59ee5a2d82a11; original benchmark blob 096960f1aaf7f5053992d8a673f5186971862d28 is identical on #1694 and #1716.

The benchmark accepted missing, extra, reordered and corrupt timing rows. Require exact row count and compare each row's address, input length and gas to the requested case before grouping; require nonnegative monotonic quantiles. The timing numbers are still report-only; the existing native correctness and proof steps are unchanged.

Local verification: Python test-bench.py -v, using actual benchmark main, a temporary input file, eight built-in hash cases, synthetic subprocess results and no published-vector downloads. Complete report accepted; all 13 controls rejected (empty, short, extra, duplicate, reorder, address, size, gas, negative, inverted, top, malformed, exit). Against original exact source, 11 controls failed to reject. Local Git blob hashes: benchmark 1c2ed26f7ada18f046a986bca3503d8fb12ff78d; regression 5c6626630753065a3879a4450186f8998a72d202. Fresh hosted native verification remains required.

Limits: equal address/length/gas rows are indistinguishable; the existing Lean timing CLI reports forwarded gas on an execution refusal, so the report cannot establish that the timed executions succeeded. No production Lean changes, new theorem, runtime dependency or performance claim. No local Lean, Lake or shared Mac coordination available. No main merge, release or shared dispatch.
