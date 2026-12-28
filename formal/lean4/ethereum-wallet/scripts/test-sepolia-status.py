"""Drive the native status reader from offline recordings only."""
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

from sepolia_fixtures import ALICE, BOB, IN, RAW_IN, RAW_OUT, fixture, pin

ROOT = Path(__file__).resolve().parents[1]
HOST = ROOT / "scripts/sepolia-capture.py"
# Another signed simple Sepolia transfer by Alice at nonce 7, from the
# independent oracle known answer in the wallet's original signing tests.
SOURCE = (ROOT / "EthereumWallet/SepoliaTests.lean").read_text()
ALT = "0x" + re.search('private def expected := "([0-9a-f]+)"', SOURCE)[1]
ALTERNATE = "0x" + re.search(r'private def raw : ByteArray := hex\s+"([0-9a-f]+)"', SOURCE)[1]
FIELDS, _, REPLIES = fixture()
transfer = runpy.run_path(str(HOST.with_name("sepolia-review.py")))["transfer"]


# EthereumJS sepolia-gas.mjs with value 1 wei, recipient 0x35 repeated
# 20 times and gas limit 21000. Published example only. Never submit.
ONE_WEI_HASH = "0x4d8ec3e2b58eca52c2c7f029a31911a107d0e47bc9b86d20a26630de77949f7e"
ONE_WEI_RAW = (
    "0x02f86d83aa36a707843b9aca0084b2d05e0082520894353535353535353535353535353535353535353501"
    "80c001a05d3a3a02d986f0101e60dd85aaaf89794ee75f8606b04b6461162d01476b6df4a07024bd1f526a53"
    "736e0486a723917f47a22dad26b345142101ad8ed9e7117c0d"
)


def capture(case, offset=0):
    messages = []

    def add(n, method, params, result):
        messages.extend([dict(jsonrpc="2.0", id=offset + n, method="eth_" + method, params=params),
                         dict(jsonrpc="2.0", id=offset + n, result=result)])

    add(1, "chainId", [], "0xaa36a7")
    other = case in ("replace", "reappeared", "race", "candidate-missing", "replace-failed")
    packet = {"raw": RAW_IN, "candidateRaw": ALTERNATE if other else None}
    messages.extend([{"local": "status-envelopes", "hash": IN}, packet])
    receipt = REPLIES[2]["result"].copy()
    if case in ("failed", "replace-failed"):
        receipt["status"] = "0x0"
    tx = IN
    if other or case in ("unknown", "pending"):
        add(2, "getTransactionReceipt", [IN], None)
        pending = {"hash": IN, "type": "0x2", "from": ALICE, "to": BOB, "nonce": "0x7",
                   "chainId": "0xaa36a7", "gas": "0x5208", "value": hex(int(FIELDS[3])),
                   "maxFeePerGas": "0xb2d05e00", "maxPriorityFeePerGas": "0x3b9aca00",
                   "input": "0x", "accessList": [], "blockNumber": None, "blockHash": None,
                   "transactionIndex": None}
        add(3, "getTransactionByHash", [IN], pending if case in ("pending", "race") else None)
        if not other:
            return messages
        tx = ALT
        receipt.update(transactionHash=ALT, to="0x" + "35" * 20)
        add(4, "getTransactionReceipt", [ALT], None if case == "candidate-missing" else receipt)
        if case in ("candidate-missing", "race"):
            return messages
    else:
        add(2, "getTransactionReceipt", [IN], receipt)
    height = 15 if case == "included" else 18 if case == "later" else 16
    add(5, "getBlockByNumber", ["finalized", False],
        {"number": hex(height), "hash": pin(33 if case == "conflict" else height)})
    add(6, "getBlockByNumber", ["0x10", False],
        {"number": "0x10", "hash": pin(43 if case == "reorg" else 16), "transactions": [pin(99), tx]})
    if case in ("conflict", "reorg"):
        return messages
    again = receipt.copy()
    if case == "moved":
        again.update(blockNumber="0x11", blockHash=pin(17))
    add(7, "getTransactionReceipt", [tx], None if case == "gone" else again)
    if other:
        add(8, "getTransactionReceipt", [IN], REPLIES[2]["result"] if case == "reappeared" else None)
    return messages


def check(code, *streams):
    with TemporaryDirectory() as directory:
        paths = []
        for i, stream in enumerate(streams):
            path = Path(directory) / str(i)
            path.write_bytes(b"".join(json.dumps(row, separators=(",", ":")).encode() + b"\n"
                                      for row in stream))
            paths.append(path)
        proc = subprocess.run([sys.executable, HOST, "--status", *FIELDS, *paths],
                              capture_output=True, timeout=35)
    assert proc.returncode == code, (proc.returncode, proc.stderr, proc.stdout[:180])
    assert b"02f874" not in proc.stdout + proc.stderr
    if code == 1:
        assert not proc.stdout
        return
    return json.loads(proc.stdout)


for case, observation, code in [
    ("pending", "pending", 2), ("unknown", "unknown", 2), ("candidate-missing", "unknown", 2),
    ("included", "included", 2), ("equal", "rpc-finalized", 0), ("later", "rpc-finalized", 0),
    ("failed", "rpc-finalized", 2), ("replace", "replaced", 2), ("replace-failed", "replaced", 2),
    *[(x, "unstable", 2) for x in ("conflict", "reorg", "gone", "moved", "race", "reappeared")],
]:
    report = check(code, capture(case))
    assert report["observation"] == observation and report["trust"] == "rpc-only", case
    assert report["hash"] == IN and report["nonce"] == "7"
    if observation == "replaced":
        destination = "0x" + "35" * 20
        assert report["recipient"] == BOB and report["replacementRecipient"] == destination
        assert report["replacementAmountWei"] == "10000000000000000"
        page = transfer(report)
        outcome = "failed" if case == "replace-failed" else "succeeded"
        assert f"Replacement receipt {outcome}" in page and "No receipt for the original payment" in page
        assert "Replacement value 0.01 test ETH" in page and "Replacement recipient <code>" + destination in page
        assert page.index(BOB) < page.index(IN) < page.index(destination) < page.index(ALT)
    else:
        assert "replacementRecipient" not in report and "replacementAmountWei" not in report
    if "observedHash" in report:
        assert report["observedHash"] == (ALT if observation == "replaced" else IN)
        assert report["observedSuccess"] == (case not in ("failed", "replace-failed"))
        assert report["rpcFinalized"] == (case != "included")

for case, i, changes in [
    ("unknown", 3, {"raw": RAW_OUT}), ("replace", 3, {"candidateRaw": RAW_IN}),
    ("replace", 3, {"candidateRaw": RAW_OUT}), ("replace", 3, {"candidateRaw": ALTERNATE[:-2]}),
    ("pending", 7, {"from": BOB}), ("pending", 7, {"nonce": "0x8"}),
    ("pending", 7, {"blockNumber": "0x10"}), ("pending", 7, {"value": "0x1"}),
    ("equal", 5, {"transactionHash": ALT}), ("equal", 7, {"number": "0x010"}),
    ("equal", 9, {"transactions": [IN, IN]}), ("equal", 9, {"number": "0xf"}),
    ("equal", 11, {"status": "0x2"}), ("replace", 9, {"to": BOB}),
]:
    stream = capture(case)
    if i == 3:
        stream[i].update(changes)
    else:
        stream[i]["result"].update(changes)
    check(1, stream)

different = json.loads(json.dumps(capture("replace")).replace(ALT, ONE_WEI_HASH))
different[3]["candidateRaw"] = ONE_WEI_RAW
report = check(2, different)
assert report["amountWei"] == FIELDS[3] and report["replacementAmountWei"] == "1"
assert "Replacement value 0.000000000000000001 test ETH" in transfer(report)
assert not check(2, different, capture("replace", 100))["agree"]

same_hash = capture("later")
same_hash[7]["result"]["hash"] = pin(16)
assert check(2, same_hash[:10])["observation"] == "unstable"
assert check(0, capture("equal"), capture("equal", 100))["agree"]
assert not check(2, capture("equal"), capture("later", 100))["agree"]
assert not check(2, capture("equal"), capture("reorg", 100))["agree"]
print("PASS: 17 lifecycle cases, 14 refusals and four paired status comparisons")
