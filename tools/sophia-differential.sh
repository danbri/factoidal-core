#!/usr/bin/env bash
# tools/sophia-differential.sh — the Sophia differential with one command
# (https://github.com/danbri/factoidal-core/issues/1563).
#
# Checks the fixtures, then runs tools/sophia-differential.py, which builds the
# Sophia oracle (tools/differential/sophia, Cargo.lock pinned), runs Sophia and
# the Lean engine on every W3C RDF syntax, RDF 1.2 canonical-form and RDFC-1.0
# test, joins the outcomes, and gates on
# tools/differential/sophia/expected-lean-failures.json.
#
# Needs: cargo; the Lean binaries l4w3c and l4factoidal in bin/<platform>/
# (tools/fetch-builds.sh) or formal/lean4/.lake/build/bin/.
#
# Exit: 0 no new "only Factoidal wrong" case and no stale expected failure;
#       1 a new case, or a listed case that no longer fails;
#       2 an environment or join error.
# Record: docs/designissues/2026-12-09-sophia-differential.md
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT" || exit 2
command -v cargo >/dev/null || { echo "sophia-differential: cargo is required" >&2; exit 2; }
CHECK_RC=0
tools/ensure-test-env.sh --check >/dev/null 2>&1 || CHECK_RC=$?
if [ "$CHECK_RC" -ne 0 ]; then
  echo "sophia-differential: fixtures missing (tools/ensure-test-env.sh exit $CHECK_RC); run tools/ensure-test-env.sh" >&2
  exit 2
fi
OUT="${SOPHIA_DIFF_OUT:-.claude-runs/sophia-differential}"
mkdir -p "$OUT"
# No `set -e`: the exit code of the Python step is read from PIPESTATUS.
python3 tools/sophia-differential.py --out "$OUT" --json "$OUT/joined.jsonl" --report "$OUT/table.md" "$@" \
  2>&1 | tee "$OUT/run.log"
RC=${PIPESTATUS[0]}
exit "$RC"
