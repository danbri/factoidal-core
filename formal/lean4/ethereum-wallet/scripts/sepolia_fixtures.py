"""Assemble deterministic public offline captures for the Foafnaut screen."""
import json
from pathlib import Path

VECTORS = Path(__file__).resolve().parents[1] / "vectors"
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
        blocks = json.loads((VECTORS / "sepolia-witnesses.json").read_bytes())
        for number, idx in [(height - 1, 4), (height, 3)]:
            block = blocks[str(number)]
            replies[idx]["result"]["stateRoot"] = block["stateRoot"]
            ref = {"blockHash": pin(number), "requireCanonical": True}
            for address in (sender, recipient):
                add("eth_getProof", [address, [], ref], block[address])
    return [tx, sender, recipient, str(amount)], queries, replies


def witnesses(reverse=False):
    args, queries, replies = fixture(reverse, accounts=True)
    return ["--accounts", *args], queries, replies


def inclusion(name):
    vector = json.loads((VECTORS / "sepolia-ordered.json").read_bytes())[name]
    index = {"first": 0, "wide": 128, "middle": 256}.get(name, 1)
    args, qs, rs = witnesses(reverse=index == 1)
    args[0] = "--proofs"
    block = rs[3]["result"]
    block.update(vector["roots"])
    block["transactions"] = [pin(i) for i in range(index)] + [args[1]]
    if name == "middle":
        block["transactions"].extend("0x" + format(i, "064x") for i in range(index + 1, 274))
    rs[2]["result"].update(transactionIndex=hex(index), cumulativeGasUsed=hex(21000 * (index + 1)),
                           logs=[], logsBloom="0x" + "00" * 256)
    qs.append({"local": "ordered-proofs", "blockHash": block["hash"], "index": index})
    rs.append(vector["packet"])
    return args, qs, rs


MINER = "0x" + "ab" * 20


def execution(name, state="pre"):
    args, qs, rs = inclusion(name)
    args[0] = "--execute"
    block = rs[3]["result"]
    block.update(miner=MINER, timestamp="0x65000000", gasLimit="0x1c9c380",
                 gasUsed=rs[2]["result"]["cumulativeGasUsed"], mixHash=pin(28))
    states = json.loads((VECTORS / "sepolia-witnesses.json").read_bytes())
    if name == "first":
        ref = {"blockHash": block["parentHash"], "requireCanonical": True}
        qs.append({"jsonrpc": "2.0", "id": 20, "method": "eth_getProof", "params": [MINER, [], ref]})
        rs.append({"jsonrpc": "2.0", "id": 20, "result": states["15"][MINER]})
    else:
        qs.append({"local": "execution-prestate", "blockHash": block["hash"], "index": 1})
        rs[4]["result"] = execution("first")[2][3]["result"]
        pre = states[state]
        rs.append({"stateRoot": pre["stateRoot"], "sender": pre[BOB], "recipient": pre[ALICE],
                   "beneficiary": pre[MINER]})
    return args, qs, rs


def return_capture():
    args, qs, rs = execution("first")
    qs, rs = qs[:19], rs[:19]
    block = rs[3]["result"]
    ref = {"blockHash": block["hash"], "requireCanonical": True}

    def add(method, params, result):
        i = len(qs) + 1
        qs.append(dict(jsonrpc="2.0", id=i, method="eth_" + method, params=params))
        rs.append(dict(jsonrpc="2.0", id=i, result=result))

    add("getBlockByNumber", ["0x10", False], block.copy())
    add("getBlockByNumber", ["latest", False], block.copy())
    add("getBalance", [BOB, ref], rs[11]["result"])
    add("getBalance", [ALICE, ref], rs[10]["result"])
    add("getTransactionCount", [BOB, ref], "0x0")
    add("getProof", [BOB, [], ref], rs[18]["result"].copy())
    add("getProof", [ALICE, [], ref], rs[17]["result"].copy())
    add("getTransactionCount", [BOB, "pending"], "0x0")
    add("getBlockByNumber", ["latest", False], block.copy())
    return ["--return", "9000000000000000", "1000000000", "3000000000", *args[1:]], qs, rs


def recordings():
    headers = json.loads((VECTORS / "sepolia-headers.json").read_bytes())
    for name in ("first", "second", "return"):
        _, queries, replies = return_capture() if name == "return" else execution(name)
        def replace_pin(value):
            for height in (15, 16, 17):
                if value == pin(height):
                    return headers[str(height)]["hash"]
            return value

        for q, r in zip(queries, replies, strict=True):
            if "blockHash" in q:
                q["blockHash"] = replace_pin(q["blockHash"])
            if q.get("method") == "eth_getTransactionReceipt":
                item = r["result"]
                item["blockHash"] = replace_pin(item["blockHash"])
            for i, param in enumerate(q.get("params", [])):
                if isinstance(param, dict) and "blockHash" in param:
                    param["blockHash"] = replace_pin(param["blockHash"])
                elif isinstance(param, str):
                    q["params"][i] = replace_pin(param)
            if q.get("method") in ("eth_getBlockByHash", "eth_getBlockByNumber"):
                r["result"] = headers[str(int(r["result"]["number"], 16))]
        data = "".join(json.dumps(item, separators=(",", ":")) + "\n"
                       for pair in zip(queries, replies) for item in pair)
        yield VECTORS / ("sepolia-" + name + ".jsonl"), data.encode("ascii")
        if name == "second":
            # Simulate a later public lookup of the return hash. The peer
            # claims that its finalized tag is at the inclusion block.
            block = replies[3]["result"]
            rows = list(zip(queries[:3], replies[:3]))
            for i, selector in [(4, "finalized"), (5, block["number"])]:
                rows.append((dict(jsonrpc="2.0", id=i, method="eth_getBlockByNumber",
                                  params=[selector, False]),
                             dict(jsonrpc="2.0", id=i, result=block)))
            rows.append((dict(queries[2], id=6), dict(replies[2], id=6)))
            track = "".join(json.dumps(item, separators=(",", ":")) + "\n"
                            for pair in rows for item in pair)
            yield VECTORS / "sepolia-track.jsonl", track.encode("ascii")


if __name__ == "__main__":
    for path, data in recordings():
        path.write_bytes(data)
