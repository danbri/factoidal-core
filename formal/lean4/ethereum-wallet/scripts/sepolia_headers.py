"""Test-only regeneration of synthetic headers with the locked Node oracle."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess

from sepolia_fixtures import RAW_IN, RAW_OUT, MINER, execution, pin

HERE = Path(__file__).resolve().parent

def complete(block, parent_hash, txs, prague):
    block.update(logsBloom="0x" + "00"*256, extraData="0x0000ff" if prague else "0x",
                 parentHash=parent_hash)
    proc = subprocess.run(["node", HERE / "differential/sepolia-block.mjs"],
                          input=json.dumps(dict(block=block, transactions=txs, prague=prague)),
                          capture_output=True, text=True, check=True, timeout=10)
    evidence = json.loads(proc.stdout)
    block.update(evidence["fields"], hash=evidence["hash"], transactions=evidence["hashes"])
    return evidence


def chain(padded=None):
    _, qa, ra = execution("first")
    _, qb, rb = execution("second")
    p, a, b = ra[4]["result"], ra[3]["result"], rb[3]["result"]
    p.update(miner=MINER, timestamp="0x64fffff4", gasLimit="0x1c9c380", gasUsed="0x0",
             mixHash=pin(27), transactionsRoot=pin(88), receiptsRoot=pin(89))
    complete(p, p["parentHash"], [], False)
    if padded:
        qa[1]["params"][0] = qa[2]["params"][0] = padded["hash"]
        ra[1]["result"] = padded["raw"]
        ra[2]["result"]["transactionHash"] = padded["hash"]
        a["transactionsRoot"] = padded["transactionsRoot"]
        ra[19]["transactionProof"] = padded["transactionProof"]
    incoming = complete(a, p["hash"], [padded["raw"] if padded else RAW_IN], False)
    ra[19]["headerRlp"] = incoming["header"]
    b["timestamp"] = "0x6500000c"
    rb[19]["headerRlp"] = complete(b, a["hash"], ["0xc180", RAW_OUT], True)["header"]
    rb[4]["result"] = deepcopy(a)
    for qs, rs in [(qa, ra), (qb, rb)]:
        for i, (q, r) in enumerate(zip(qs, rs, strict=True)):
            child, parent = rs[3]["result"]["hash"], rs[4]["result"]["hash"]
            if i == 2:
                r["result"]["blockHash"] = child
            elif i in (3, 4):
                q["params"][0] = child if i == 3 else parent
            elif "local" in q:
                q["blockHash"] = child
            elif i >= 5:
                q["params"][-1]["blockHash"] = parent if i < 10 or i in (15, 16, 20) else child
    return ((qa, ra), (qb, rb)), incoming["raw"]


def headers(legs):
    (_, ra), (_, rb) = legs
    a = ra[3]["result"]
    later = dict(a, number="0x11", baseFeePerGas="0x5f5e1000", timestamp="0x6500000c")
    complete(later, a["hash"], [RAW_IN], False)
    return {"15": ra[4]["result"], "16": a, "17": rb[3]["result"], "renewal": later}


if __name__ == "__main__":
    print(json.dumps(headers(chain()[0]), indent=2))
