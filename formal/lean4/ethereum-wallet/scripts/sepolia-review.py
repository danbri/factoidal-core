"""Read-only Foafnaut view of checked recordings. Same arguments as sepolia-capture.py."""
import html
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
from pathlib import Path
import secrets
import subprocess
import sys

CAPTURE = Path(__file__).with_name("sepolia-capture.py")
WARNING = ("EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC "
           "SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.")
HEADER = """<!doctype html><html><head><meta charset=utf-8><title>Foafnaut | Sepolia record</title>
<style>body{background:#eef3f7;color:#16304b;font:17px sans-serif;margin:24px}
main{background:white;padding:24px;max-width:760px;margin:auto;border:1px solid #cedae4}
h1{font-size:30px;margin:12px 0}h2{font-size:21px;margin:18px 0 8px}p{margin:9px 0}
code{font:14px monospace}strong{color:#00675c}.note{background:#fff1cf;padding:12px;color:#713d04}
</style></head><body><main><strong>FOAFNAUT &nbsp; / &nbsp; SEPOLIA &nbsp; 11155111</strong>
<p class=note>Saved evidence only. Data may be simulated or stale. No live chain or finality check.
Never send funds to addresses shown here.</p>"""


def amount(wei, places=18):
    digits = str(int(wei)).zfill(places + 1)
    return (digits[:-places] + "." + digits[-places:]).rstrip("0").rstrip(".")


def field(r, key):
    return html.escape(str(r[key]))


def transfer(r):
    # Display Lean's conclusions, without accepting HTML or recomputing any protocol decision.
    if r["chainId"] != 11155111 or r["trust"] != "rpc-only":
        raise ValueError
    status = r["observation"]
    if status == "unknown" and r.get("envelopeChecked") is False:
        return (f"<h1>Unknown</h1><p>Requested transaction hash</p><code>{field(r,'hash')}</code>"
                "<p>No signed bytes, transaction or receipt found. Sender and nonce are unverified.</p>"
                "<p class=note>Later inclusion is possible. Do not resubmit automatically.</p>")
    title = {"pending": "Pending", "unknown": "Unknown", "unstable": "Placement changed",
             "no-receipt": "No receipt", "replaced": "Replaced by another transaction",
             "included": "Included", "rpc-finalized": "Finalized according to RPC"}[status]
    if "success" in r:
        title += " · Receipt succeeded" if r["success"] else " · Receipt failed"
    page = f"""<h1>{title}</h1><p>Requested value {amount(r['amountWei'])} test ETH · Nonce {field(r,'nonce')}</p>
<p>From <code>{field(r,'sender')}</code></p><p>To <code>{field(r,'recipient')}</code></p>
<p>Transaction hash</p><code>{field(r,'hash')}</code>"""
    if "signingHash" in r:
        page += f"<p>Signing hash</p><code>{field(r,'signingHash')}</code>"
    if status in ("pending", "unknown", "unstable", "no-receipt"):
        page += "<p class=note>Later inclusion is possible. Do not resubmit automatically.</p>"
    if "observedHash" in r:
        outcome = "succeeded" if r["observedSuccess"] else "failed"
        label = "Observed"
        if status == "replaced":
            label = "Replacement"
            page += f"""<p class=note>No receipt for the original payment. Another transaction used the same sender and nonce.</p>
<p>Replacement value {amount(r['replacementAmountWei'])} test ETH</p>
<p>Replacement recipient <code>{field(r,'replacementRecipient')}</code></p>"""
        page += f"""<h2>{label} receipt {outcome} · Block {field(r,'height')}</h2>
<code>{field(r,'observedHash')}</code><p>Block hash</p><code>{field(r,'blockHash')}</code>
<p>RPC finalized tag at block {field(r,'finalizedTagHeight')}</p>"""
    if "block" not in r:
        return page + "<p>Lean checked the signed bytes, hash and sender.</p><p>RPC status only. No balance evidence in this record.</p>"
    page += f"""<h2>Fee {amount(r['feeWei'])} test ETH</h2>
<p>Gas used {field(r,'gasUsed')} at {amount(r['effectiveGasPriceWei'], 9)} gwei · Index {field(r,'index')}</p>
<p>Signed gas limit {field(r,'gasLimit')}</p>"""
    if not r["balancesAgree"]:
        page += "<p class=note>Account observations do not match an isolated transfer. Check other activity.</p>"
        if not r["nonceMatches"]:
            page += (f"<p>Unexpected sender nonce · Before {field(r['parent'],'senderNonce')} · "
                     f"After {field(r['block'],'senderNonce')}</p>")
        if not r["parentCoversMaxDebit"]:
            page += "<p>The sender’s parent balance cannot cover the maximum debit.</p>"
        page += (f"<p>Unexplained change in wei · Sender {field(r,'senderResidualWei')} · "
                 f"Recipient {field(r,'recipientResidualWei')}</p>"
                 "<p>Positive means extra credit, negative means extra debit. "
                 "Offsetting changes can cancel. The cause is unknown.</p>")
    for key, label in [("parent", "Before"), ("block", "After")]:
        pin = r[key]
        page += f"""<h2>{label} · Block {field(pin,'height')}</h2><code>{field(pin,'hash')}</code>
<p>Sender {amount(pin['senderWei'])} · Recipient {amount(pin['recipientWei'])} test ETH</p>"""
    page += "<h2>Evidence</h2><p>Lean checked the signed bytes, hash and sender.</p>"
    if r.get("systemTransferLogChecked") is True:
        page += "<p>ETH transfer log and receipt bloom match the signed transfer.</p>"
        if "execution" in r:
            page += "<p>Log checked separately. The Cancun replay does not implement Amsterdam rules.</p>"
    if "accountEvidence" in r:
        page += "<p>Both accounts checked against supplied state roots.</p>"
    if "inclusionEvidence" in r:
        page += "<p>Transaction and receipt checked against supplied trie roots.</p>"
    else:
        page += "<p>Inclusion and receipt status rely on RPC.</p>"
    if r.get("linkedHeaderHashesChecked") is True:
        page += ("<p>Lean recomputed both block hashes and checked the parent link. "
                 "The inclusion block hash came from RPC.</p>")
    if r.get("childHeaderHashChecked") is True:
        page += ("<p>Lean recomputed the inclusion block hash and checked its roots and fee inputs. "
                 "The expected hash came from RPC.</p>")
    if "execution" in r:
        page += f"<p>Simple transfer replay matched using {field(r['execution'],'prestate')}.</p>"
    return page + "<p>Canonical chain and supplied roots are unauthenticated.</p>"


def render(record, allow_plan):
    if "received" in record:
        gap = record["interveningBlocks"]
        boundary = ("Shared block hash and state root" if gap == 0 else
                    f"{int(gap)} intervening blocks · Ancestry unverified")
        match = ("<p>Return signing hash matches the supplied preview. "
                 "This does not establish consent.</p>"
                 if record.get("returnSigningHashMatched") is True else "")
        return (f"<h1>Two-way transfer</h1>{match}<p>{boundary}</p>"
                f"<p>Combined fees {amount(record['totalFeeWei'])} test ETH</p>"
                f"<p>Between transfers in wei · Alice {field(record,'aliceGapWei')} · "
                f"Bob {field(record,'bobGapWei')} · Alice nonce change {field(record,'aliceGapNonce')}</p>"
                "<h2>Alice to Bob</h2>" + transfer(record["received"]) +
                "<h2>Bob to Alice</h2>" + transfer(record["returned"]))
    if "incoming" not in record:
        return transfer(record)
    page = transfer(record["incoming"])
    if not allow_plan:
        return page
    p = record["plan"]
    if record.get("quoteHeaderHashesChecked") is True:
        page += "<p>Lean checked the numbered block and both latest header hashes for this quote.</p>"
    return page + f"""<h2>Unsigned return · {amount(p['amountWei'])} test ETH</h2>
<p>To <code>{field(p,'recipient')}</code></p>
<p>At block {field(p,'height')} · Balance {amount(p['balanceWei'])} test ETH · Nonce {field(p,'nonce')}</p>
<p>Gas limit {field(p,'gasLimit')} · Tip cap {amount(p['tipCapWei'], 9)} gwei · Fee cap {amount(p['feeCapWei'], 9)} gwei</p>
<p>Estimated fee {amount(p['estimatedFeeWei'])} · Maximum debit {amount(p['maxDebitWei'])} test ETH</p>
<p>Return signing hash</p><code>{field(p,'signingHash')}</code>
<p>Historical preview only. No signature or submission.</p>"""


def checked_page(args):
    proc = subprocess.run([sys.executable, CAPTURE, *args], capture_output=True, timeout=40)
    if proc.returncode not in (0, 2):
        raise ValueError
    record = json.loads(proc.stdout)
    page = HEADER
    if "agree" not in record:
        page += ("<p>One pair of recordings</p>" if "received" in record else "<p>One recording</p>")
        page += render(record, proc.returncode == 0)
    elif record["agree"]:
        label = "Two pairs of recordings" if "received" in record["first"] else "Two recordings"
        page += f"<p>{label} agree. Source independence is unknown.</p>"
        page += render(record["first"], proc.returncode == 0)
    else:
        page += "<p class=note>Recordings disagree. No shared conclusion or return quote.</p>"
        if "received" in record["first"]:
            for leg, direction in (("received", "Alice to Bob"), ("returned", "Bob to Alice")):
                first, second = (record[key][leg]["block"] for key in ("first", "second"))
                if first["hash"] != second["hash"]:
                    page += f"<h2>{direction} · Different inclusion blocks</h2>"
                    for n, pin in enumerate((first, second), 1):
                        page += (f"<p>Recording {n} · Block {field(pin,'height')}</p>"
                                 f"<code>{field(pin,'hash')}</code>")
        for key, label in [("first", "Recording 1"), ("second", "Recording 2")]:
            page += f"<h2>{label}</h2>" + render(record[key], False)
    return (page + "</main></body></html>").encode()


class Review(BaseHTTPRequestHandler):
    timeout = 5

    def log_message(self, *args):
        pass

    def do_GET(self):
        if (self.headers.get_all("Host") != [self.server.authority]
                or self.path != self.server.route or "Origin" in self.headers):
            return self.send_error(404)
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(self.server.page)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Content-Security-Policy",
                         "default-src 'none'; style-src 'unsafe-inline'; form-action 'none'; "
                         "frame-ancestors 'none'; base-uri 'none'")
        self.end_headers()
        self.wfile.write(self.server.page)


if __name__ == "__main__":
    print(WARNING, file=sys.stderr)
    try:
        content = checked_page(sys.argv[1:])
    except (OSError, ValueError, KeyError, subprocess.SubprocessError):
        sys.exit("Recording refused")
    with HTTPServer(("127.0.0.1", 0), Review) as server:
        server.page = content
        server.authority = f"127.0.0.1:{server.server_port}"
        server.route = "/" + secrets.token_hex(16)
        print("http://" + server.authority + server.route, flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass
