"""Drive the compiled reader with deterministic offline RPC replies.

No network. Expected envelopes from the EthereumJS oracle in the #1722 note.
The fixture server checks every request, including IDs, method order,
addresses, exact block hashes and canonicality flags.
"""
import json
from pathlib import Path
import struct
import subprocess

BINARY = Path(__file__).resolve().parents[1] / ".lake/build/bin/sepolia-replay"
ALICE = "0x9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f"
BOB = "0x7e5f4552091a69125d5dfcb7b8c2659029395bdf"
IN = "0x0cc7ff5716e3af61a50b83250287265ef9bb6a42c439590ad7bce8e2aab0f2b7"
OUT = "0x32464e15162a329c94a245177576d6157448caf01adc4e682e2eb05bb08e44c8"
RAW_IN = ("0x02f87483aa36a707843b9aca0084b2d05e00825208947e5f4552091a69125d5dfcb7b8c2659029395bdf872386f26fc1000080c001"
          "a0b373b0161f416b40490d7268cf98b966aef0ab02c377d74750c31d239c594c25a03222b009f1a6ca7730b9e405afc7896552b880fbf49020e6b5bd2ece6ade837e")
RAW_OUT = ("0x02f87483aa36a780843b9aca0084b2d05e00825208949d8a62f656a8d1615c1294fd71e9cfb3e4855a4f871ff973cafa800080c080"
           "a02a6e0606056e3e820748487f51518c964bf357d62db93925330862ba5de5c113a044a3780e254f91638e3c32b02ea0d2df3adf77ca50492fe5159b4081fb3e08fc")
FEE = 52_500_000_000_000


def pin(height):
    return "0x" + ("%02x" % height) * 32


def fixture(reverse=False, accounts=False):
    tx, raw, sender, recipient, amount, height, nonce, before, after = (
        (OUT, RAW_OUT, BOB, ALICE, 9_000_000_000_000_000, 17, 0,
         (10_000_000_000_000_000, 9_947_500_000_000_000),
         (947_500_000_000_000, 18_947_500_000_000_000)) if reverse else
        (IN, RAW_IN, ALICE, BOB, 10_000_000_000_000_000, 16, 7,
         (20_000_000_000_000_000, 0), (9_947_500_000_000_000, 10_000_000_000_000_000))
    )
    queries, replies = [], []

    def add(method, params, result):
        query = {"jsonrpc": "2.0", "id": len(queries) + 1, "method": method, "params": params}
        queries.append(query)
        replies.append({"jsonrpc": "2.0", "id": query["id"], "result": result})

    add("eth_chainId", [], "0xaa36a7")
    add("eth_getRawTransactionByHash", [tx], raw)
    add("eth_getTransactionReceipt", [tx], {
        "transactionHash": tx, "from": sender, "to": recipient, "type": "0x2",
        "blockHash": pin(height), "blockNumber": hex(height), "transactionIndex": "0x1",
        "gasUsed": "0x5208", "effectiveGasPrice": "0x9502f900", "status": "0x1"})
    for number in (height, height - 1):
        add("eth_getBlockByHash", [pin(number), False], {
            "number": hex(number), "hash": pin(number), "parentHash": pin(number - 1),
            "baseFeePerGas": "0x59682f00", "transactions": [pin(99), tx] if number == height else []})
    for number, balances, n in [(height - 1, before, nonce), (height, after, nonce + 1)]:
        ref = {"blockHash": pin(number), "requireCanonical": True}
        add("eth_getBalance", [sender, ref], hex(balances[0]))
        add("eth_getBalance", [recipient, ref], hex(balances[1]))
        add("eth_getTransactionCount", [sender, ref], hex(n))
        add("eth_getCode", [sender, ref], "0x")
        add("eth_getCode", [recipient, ref], "0x")
    if accounts:
        blocks = json.loads((BINARY.parents[3] / "vectors/sepolia-witnesses.json").read_bytes())
        for number, idx in [(height - 1, 4), (height, 3)]:
            block = blocks[str(number)]
            replies[idx]["result"]["stateRoot"] = block["stateRoot"]
            ref = {"blockHash": pin(number), "requireCanonical": True}
            for address in (sender, recipient):
                add("eth_getProof", [address, [], ref], block[address])
    return [tx, sender, recipient, str(amount)], queries, replies


def frame(data):
    return struct.pack(">I", len(data)) + data


def run(args, queries, replies, code, count=15, wire=None):
    if wire is None:
        wire = b"".join(frame(json.dumps(r).encode()) for r in replies)
    proc = subprocess.run([BINARY, *args], input=wire, capture_output=True, timeout=12)
    lines = [json.loads(line) for line in proc.stdout.splitlines()]
    assert proc.returncode == code, (proc.returncode, proc.stderr, lines[-1:])
    report = lines.pop() if code != 1 else None
    assert lines == queries[:count], (count, lines[-1:])
    assert b"02f874" not in proc.stdout + proc.stderr
    if report:
        assert report["trust"] == "rpc-only" and report["chainId"] == 11155111
        assert [report[k] for k in ("hash", "sender", "recipient", "amountWei")] == args[-4:]
    return report


for reverse in (False, True):
    args, queries, replies = fixture(reverse)
    report = run(args, queries, replies, 0)
    assert report["success"] and report["balancesAgree"] and report["index"] == 1
    assert report["feeWei"] == str(FEE) and report["gasUsed"] == 21000
    assert report["effectiveGasPriceWei"] == "2500000000"
    for name, idx in [("parent", 5), ("block", 10)]:
        snap = report[name]
        assert snap["hash"] == queries[idx]["params"][1]["blockHash"]
        assert snap["height"] == (16 if reverse else 15) + (name == "block")
        for i, key in enumerate(["senderWei", "recipientWei", "senderNonce"]):
            assert snap[key] == str(int(replies[idx + i]["result"], 16))
    assert report["nonce"] == report["parent"]["senderNonce"]

args, queries, replies = fixture()
run([*args[:3], "1"], queries, replies, 1, 2)
run([OUT, *args[1:]], fixture(True)[1], replies, 1, 2)
run(args, queries, replies, 1, 1, b"\x00\x00\x02\x01")
run(args, queries, replies, 1, 1, frame(b"\xff"))
run(args, queries, replies, 1, 1, frame(b'{"id":1,"id":1,"jsonrpc":"2.0","result":"0xaa36a7"}'))
run(args, queries, replies, 1, 1, frame(b"short")[:-1])

for i, changes, count in [
    (1, {"result": "0x1"}, 1), (2, {"result": RAW_OUT}, 2),
    (3, {"id": 2}, 3), (4, {"result": None}, 4),
    (6, {"id": 11}, 6), (6, {"error": {"code": -32000}}, 6),
    (7, {"result": "0x00"}, 7), (9, {"result": "0xef0100"}, 9),
    (15, {"result": "0x6000"}, 15),
]:
    args, queries, replies = fixture()
    replies[i-1].update(changes)
    run(args, queries, replies, 1, count)

for i, changes, count in [
    (4, {"transactions": [IN, IN]}, 4), (4, {"transactions": ["0xzz", IN]}, 4),
    (3, {"transactionIndex": "0x0"}, 4), (4, {"hash": pin(42)}, 4),
    (4, {"parentHash": pin(42)}, 5), (5, {"number": "0xe"}, 5),
    (4, {"baseFeePerGas": "0x1"}, 15), (3, {"gasUsed": "0x5209"}, 15),
]:
    args, queries, replies = fixture()
    replies[i-1]["result"].update(changes)
    if "parentHash" in changes:
        # The reader must request the claimed parent, then reject the unrelated answer.
        queries[4]["params"][0] = changes["parentHash"]
    run(args, queries, replies, 1, count)

args, queries, replies = fixture()
replies[2]["result"] = None
assert run(args, queries, replies, 2, 3)["observation"] == "no-receipt"
args, queries, replies = fixture()
replies[11]["result"] = "0x1"
assert not run(args, queries, replies, 2)["balancesAgree"]
replies[2]["result"]["status"] = "0x0"
replies[10]["result"] = hex(20_000_000_000_000_000 - FEE)
replies[11]["result"] = "0x0"
failed = run(args, queries, replies, 2)
assert not failed["success"] and failed["balancesAgree"]
print("PASS: two pinned RPC replays and 26 negative or inconclusive cases")


def compare(change, code, agrees):
    args, q1, r1 = fixture()
    _, q2, r2 = fixture()
    for item in q2 + r2:
        item["id"] += 100
    if change == "balance":
        # The same net credit, different absolute values. Each replay alone passes.
        for index in (6, 11):
            r2[index]["result"] = hex(int(r2[index]["result"], 16) + 1)
    if change == "block":
        # Same height and transaction on another branch.
        r2[2]["result"]["blockHash"] = pin(88)
        r2[3]["result"]["hash"] = pin(88)
        q2[3]["params"][0] = pin(88)
        for q in q2[10:]:
            q["params"][1]["blockHash"] = pin(88)
    if change == "missing":
        for answers in (r1, r2):
            answers[2]["result"] = None
        q1, r1, q2, r2 = q1[:3], r1[:3], q2[:3], r2[:3]
    if change == "old-id":
        r2[0]["id"] = 1
        q2 = q2[:1]
    stream = b"".join(frame(json.dumps(r).encode()) for r in r1 + r2)
    proc = subprocess.run([BINARY, "--compare", *args], input=stream,
                          capture_output=True, timeout=15)
    lines = [json.loads(line) for line in proc.stdout.splitlines()]
    assert proc.returncode == code, (change, proc.stderr)
    if code != 1:
        result = lines.pop()
        assert result["agree"] is agrees
        assert (result["first"] == result["second"]) is agrees
        if change != "missing":
            assert result["first"]["balancesAgree"] and result["second"]["balancesAgree"]
    assert lines == q1 + [{"capture": 2}] + q2


compare(None, 0, True)
compare("balance", 2, False)
compare("block", 2, False)
compare("missing", 2, True)
compare("old-id", 1, False)
print("PASS: 5 paired captures, including branch and absolute balance differences")


def saved_pair(accounts=False, proofs=False, execute=False):
    import sys
    from tempfile import TemporaryDirectory
    host = Path(__file__).with_name("sepolia-capture.py")

    def line(obj):
        return json.dumps(obj, separators=(",", ":")).encode() + b"\n"

    with TemporaryDirectory() as directory:
        paths = [Path(directory, name) for name in ("first", "second")]
        for offset, path in zip((0, 100), paths):
            if execute:
                args, qs, rs = execution("first")
                fields = args[1:]
            elif proofs:
                args, qs, rs = inclusion("second")
                fields = args[1:]
            else:
                fields, qs, rs = fixture(accounts=accounts)
            for item in qs + rs:
                if "id" in item:
                    item["id"] += offset
            path.write_bytes(b"".join(line(q) + line(r) for q, r in zip(qs, rs)))

        def invoke():
            flags = ["--proofs"] if proofs else ["--accounts"] if accounts else []
            if execute:
                flags = ["--execute"]
            return subprocess.run([sys.executable, host, *flags, *fields, *paths],
                                  capture_output=True, timeout=35)

        ok = invoke()
        assert ok.returncode == 0 and json.loads(ok.stdout)["agree"], ok.stderr
        if execute:
            assert json.loads(ok.stdout)["first"]["execution"]["matchesEndAccounts"]
            return
        if proofs:
            assert json.loads(ok.stdout)["first"]["inclusionEvidence"]["trust"] == "supplied-trie-roots"
            paths[1].write_bytes(paths[1].read_bytes().replace(b'ordered-proofs', b'ordered-Proofs'))
            wrong = invoke()
            assert wrong.returncode == 1 and not wrong.stdout and b"request differs" in wrong.stderr
            return
        if accounts:
            assert json.loads(ok.stdout)["first"]["accountEvidence"]["trust"] == "supplied-state-roots"
            return
        # A short pair of missing receipts must not allow the second recording
        # to supply part of the first. Keep the combined bytes identical.
        originals = [p.read_bytes() for p in paths]
        short = []
        for data in originals:
            rows = data.splitlines(keepends=True)[:6]
            receipt = json.loads(rows[5])
            receipt["result"] = None
            rows[5] = line(receipt)
            short.append(rows)
        paths[0].write_bytes(b"".join(short[0][:4]))
        paths[1].write_bytes(b"".join(short[0][4:] + short[1]))
        split = invoke()
        assert split.returncode == 1 and not split.stdout and b"request differs" in split.stderr
        for path, data in zip(paths, originals):
            path.write_bytes(data)
        # Leave the reply untouched and change only the original RPC request.
        paths[1].write_bytes(paths[1].read_bytes().replace(
            b'"eth_getBalance","params":["' + ALICE.encode(),
            b'"eth_getBalance","params":["' + BOB.encode(), 1))
        wrong = invoke()
        assert wrong.returncode == 1 and not wrong.stdout and b"request differs" in wrong.stderr


saved_pair()
print("PASS: exact recorded requests required before reporting a comparison")


def witnesses(reverse=False):
    args, queries, replies = fixture(reverse, accounts=True)
    return ["--accounts", *args], queries, replies


for reverse in (False, True):
    args, queries, replies = witnesses(reverse)
    result = run(args, queries, replies, 0, 19)["accountEvidence"]
    assert result["trust"] == "supplied-state-roots"
    for name, idx in [("parent", 4), ("block", 3)]:
        assert result[name]["stateRoot"] == replies[idx]["result"]["stateRoot"]
        assert result[name]["senderPresent"]
        assert result[name]["recipientPresent"] == (reverse or name == "block")
        assert result[name]["recipientNonce"] == ("8" if reverse else "0")

for i, changes, count in [
    (5, {"stateRoot": None}, 15), (4, {"stateRoot": pin(1)}, 18),
    (16, {"balance": "0x1"}, 16), (16, {"nonce": "0x8"}, 16),
    (17, {"address": ALICE}, 17), (17, {"accountProof": []}, 17),
    (18, {"codeHash": pin(99)}, 18), (18, {"storageHash": pin(99)}, 18),
    (18, {"accountProof": ["0x1"]}, 18), (18, {"accountProof": ["0x00"] * 129}, 18),
    (18, {"accountProof": ["0x" + "00" * 4097]}, 18),
    (19, {"nonce": "0x1"}, 19), (19, {"storageProof": [{}]}, 19),
]:
    args, queries, replies = witnesses()
    replies[i-1]["result"].update(changes)
    run(args, queries, replies, 1, count)

args, queries, replies = witnesses()
proof = replies[18]["result"]["accountProof"]
proof[-1] = proof[-1][:-2] + ("ff" if proof[-1][-2:] != "ff" else "00")
run(args, queries, replies, 1, 19)
replies[18]["result"]["accountProof"] = replies[17]["result"]["accountProof"]
run(args, queries, replies, 1, 19)
replies[15]["id"] = 116
run(args, queries, replies, 1, 16)
run(args, queries, replies[:15], 1, 16)
replies[2]["result"] = None
run(args, queries, replies, 1, 3)
saved_pair(accounts=True)
print("PASS: supplied-root proofs in both directions, paired capture and 18 refusals")


def inclusion(name):
    vector = json.loads((BINARY.parents[3] / "vectors/sepolia-ordered.json").read_bytes())[name]
    index = {"first": 0, "wide": 128}.get(name, 1)
    args, qs, rs = witnesses(reverse=index == 1)
    args[0] = "--proofs"
    block = rs[3]["result"]
    block.update(vector["roots"])
    block["transactions"] = [pin(i) for i in range(index)] + [args[1]]
    rs[2]["result"].update(transactionIndex=hex(index), cumulativeGasUsed=hex(21000 * (index + 1)),
                           logs=[], logsBloom="0x" + "00" * 256)
    qs.append({"local": "ordered-proofs", "blockHash": block["hash"], "index": index})
    rs.append(vector["packet"])
    return args, qs, rs


for name, index in [("first", 0), ("second", 1), ("wide", 128)]:
    args, queries, replies = inclusion(name)
    report = run(args, queries, replies, 0, 20)
    assert report["index"] == index and report["accountEvidence"]["trust"] == "supplied-state-roots"
    assert report["inclusionEvidence"] == {
        "trust": "supplied-trie-roots", "transactionsRoot": replies[3]["result"]["transactionsRoot"],
        "receiptsRoot": replies[3]["result"]["receiptsRoot"],
        "previousCumulativeGas": str(21000 * index), "cumulativeGasUsed": str(21000 * (index + 1))}

for name in ("wrongDelta", "unknownType"):
    run(*inclusion(name), 1, 20)

for idx, changes in [
    (3, {"transactionsRoot": pin(1)}), (3, {"receiptsRoot": pin(1)}),
    (2, {"status": "0x0"}), (2, {"logs": [{}]}), (2, {"logsBloom": "0x" + "01" * 256}),
    (2, {"cumulativeGasUsed": "0xa411"}), (2, {"cumulativeGasUsed": None}),
]:
    args, queries, replies = inclusion("second")
    replies[idx]["result"].update(changes)
    run(args, queries, replies, 1, 20)

for key in ("transactionProof", "receiptProof", "previousProof"):
    args, queries, replies = inclusion("second")
    replies[-1][key].pop()
    run(args, queries, replies, 1, 20)

args, queries, replies = inclusion("first")
run(args, queries, replies[:-1], 1, 20)
replies[-1]["previousProof"] = inclusion("second")[2][-1]["previousProof"]
run(args, queries, replies, 1, 20)
# Move the hash and the RPC index together. The RPC projection still matches,
# but the trie leaves commit to their original slots.
args, queries, replies = inclusion("second")
replies[3]["result"]["transactions"].reverse()
replies[2]["result"]["transactionIndex"] = "0x0"
queries[-1]["index"] = 0
replies[-1]["previousProof"] = []
run(args, queries, replies, 1, 20)
saved_pair(proofs=True)
print("PASS: ordered inclusion at 0, 1 and 128, paired files, 15 refusals and altered packet request")


MINER = "0x" + "ab" * 20


def execution(name, state="pre"):
    args, qs, rs = inclusion(name)
    args[0] = "--execute"
    block = rs[3]["result"]
    block.update(miner=MINER, timestamp="0x65000000", gasLimit="0x1c9c380",
                 gasUsed=rs[2]["result"]["cumulativeGasUsed"], mixHash=pin(28))
    states = json.loads((BINARY.parents[3] / "vectors/sepolia-witnesses.json").read_bytes())
    if name == "first":
        ref = {"blockHash": block["parentHash"], "requireCanonical": True}
        qs.append({"jsonrpc": "2.0", "id": 20, "method": "eth_getProof", "params": [MINER, [], ref]})
        rs.append({"jsonrpc": "2.0", "id": 20, "result": states["15"][MINER]})
    else:
        qs.append({"local": "execution-prestate", "blockHash": block["hash"], "index": 1})
        pre = states[state]
        rs.append({"stateRoot": pre["stateRoot"], "sender": pre[BOB], "recipient": pre[ALICE],
                   "beneficiary": pre[MINER]})
    return args, qs, rs


for name in ("first", "second"):
    args, queries, replies = execution(name)
    report = run(args, queries, replies, 0, 21)
    root = replies[4]["result"]["stateRoot"] if name == "first" else replies[-1]["stateRoot"]
    assert report["execution"] == {
        "profile": "cancun-simple-transfer", "root": root, "beneficiary": MINER,
        "prestate": "parent-projection" if name == "first" else "supplied-intermediate",
        "tipWei": "21000000000000", "burnedWei": "31500000000000", "matchesEndAccounts": True}

# Each alternate prestate has genuine paths under its own supplied root.
# The poor sender covers value + actual charge but cannot cover the fee cap.
for state in ("nonce", "poor", "extra"):
    run(*execution("second", state), 1, 21)
for changes in [{"gasLimit": "0x5208"}, {"gasUsed": "0x5208"}, {"timestamp": None}, {"mixHash": "0x00"}]:
    args, queries, replies = execution("second")
    replies[3]["result"].update(changes)
    run(args, queries, replies, 1, 20)
args, queries, replies = execution("second")
run(args, queries, replies[:-1], 1, 21)
replies[-1]["stateRoot"] = replies[4]["result"]["stateRoot"]
run(args, queries, replies, 1, 21)
args, queries, replies = execution("first")
replies[-1]["result"]["accountProof"] = []
run(args, queries, replies, 1, 21)
args, queries, replies = execution("second")
replies[3]["result"]["miner"] = ALICE
replies[-1]["beneficiary"] = replies[-1]["recipient"]
run(args, queries, replies, 1, 21)
saved_pair(execute=True)
print("PASS: signed execution in both directions, paired files and 11 refusals")
