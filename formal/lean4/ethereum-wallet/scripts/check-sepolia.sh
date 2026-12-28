#!/usr/bin/env bash
# Run from formal/lean4. Offline after installing the locked test oracle.
# No live observer, operator session or network wallet is started.
set -euo pipefail
test -f ethereum-wallet/scripts/check-sepolia.sh
test "$(uname -sm)" = 'Linux x86_64'
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.33.1'
cmp lean-toolchain ethereum-wallet/lean-toolchain
test -d ethereum-wallet/scripts/differential/node_modules/@ethereumjs/tx
unset PYTHONOPTIMIZE
root=$(git rev-parse --show-toplevel)
head=$(git rev-parse HEAD)
test "$head" = "${EXPECTED_HEAD:-$head}"
git -C "$root" diff --exit-code HEAD --quiet
out="$PWD/ethereum-wallet/.lake/sepolia-evidence/$head"
mkdir -p "$out"
# Clear the previous success marker before attempting a rerun.
rm -f "$out/PASS"
exec > >(tee "$out/gate.log") 2>&1
{
  echo "$head"
  uname -sm
  lean --version
  python3 --version
  node --version
  gcc --version | head -n 1
} | tee "$out/versions.txt"
(cd "$root/third_party/hacl" && sha256sum --check --quiet SHA256SUMS)
lake build walletK256
lake -d ethereum-wallet build EthereumWallet sepolia-smoke sepolia-screen sepolia-replay \
  2>&1 | tee "$out/build.log"
(
  cd ethereum-wallet
  sha256sum .lake/build/bin/sepolia-{screen,smoke,replay} ../.lake/build/lib/libwalletK256.a \
    vectors/{brave-type2.txt,sepolia-*} scripts/differential/package-lock.json > "$out/SHA256SUMS"
  python3 scripts/check-axioms.py "$out/build.log" --out "$out/axioms.json"
  python3 scripts/check-runtime.py sepolia-smoke sepolia-screen sepolia-replay --out "$out/runtime.json"
  node scripts/differential/brave-type2.mjs
  node scripts/differential/sepolia-journey.mjs --self-test > "$out/journey-oracle.json"
  echo "PASS: EthereumJS compared both Sepolia transfers and rejected altered evidence"
  .lake/build/bin/sepolia-smoke
  .lake/build/bin/sepolia-screen --check-fixtures
  for suite in screen terminal replay ordered block linked status return observe review journey; do
    echo "Checking $suite"
    timeout 6m python3 "scripts/test-sepolia-$suite.py"
  done
  sha256sum --check --quiet "$out/SHA256SUMS"
)
(
  cd "$root"
  python3 tools/secret-type-gate.py
  python3 tools/lean-hygiene-audit.py --build-log "$out/build.log"
  python3 tools/lean-tail-recursion-audit.py --ir-dir formal/lean4/ethereum-wallet/.lake/build/ir \
    --lean-dir formal/lean4/ethereum-wallet --json "$out/recursion.json"
  python3 - "$out/recursion.json" <<'PY'
import json
import sys
with open(sys.argv[1]) as f:
    report = json.load(f)
if (report["cfiles"] < 30 or report["rows"] or report["cycles"] or report["csimp_unresolved"]):
    sys.exit("Sepolia native traversal audit failed")
PY
)
test "$(git rev-parse HEAD)" = "$head"
git -C "$root" diff --exit-code HEAD --quiet
echo "PASS: offline Sepolia gate at $head" | tee "$out/PASS"
