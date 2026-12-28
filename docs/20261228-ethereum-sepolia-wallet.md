# Foafnaut and Brave Wallet, issue #1722, 28 December 2026

## Source audit before implementation

Base danbri/factoidal-core main 7e814731cd8b4588322f1d1a0fb59ee5a2d82a11.
PR #1694 at 863d1436e00bb48eda39bb70ed6d80f28f026a91 has the same
formal/lean4/ethereum-wallet tree 22678353332d8e2f648ad806bd02bdc10e8d929b
and L4Factoidal/Crypto tree e2a145620e2fccca43094eb8b8603b9d9d02022b.
The evm-cleanroom trees differ (743a5e15b93407a30134b524fa81666917d8e433
on main and 459231c319353fe0adba91bd9b9b267eaf11f885 on #1694).
Recheck admission and execution when integrating #1085. Keep #725 and #652 open.

* Lean 4.33.1. The standalone wallet selects EVMCleanroom and local
  SHA2/Hmac modules in place. Tx validates and encodes, TxSign checks
  decoding after signing and TxDecode maps the admission decoder back to
  wallet fields. Sign and SignRfc6979 are variable-time test code. ABI
  and EIP-712 support do not provide a transfer confirmation UI.
* The README lists Keys modules absent from this wallet tree. The existing
  L4Factoidal/Crypto/K256Native.lean exposes an opaque SecretKey and HACL*
  recoverable signing. Keep secret operations there under the repository
  crypto policy. Lean must own the payload, signature checks and envelope.
  Do not pass secrets through SignMain's development CLI. No disposable
  account creation, isolated browser session storage or secure erasure is
  demonstrated here. Require host CSPRNG, isolated memory, no page access,
  persistence or logging, and explicit user action before any live signing.
* EVMCleanroom/SignedTransaction.decode, recover and runOne support raw
  admission and a limited execution path. WitnessAdmission.runAuthenticated
  checks witnesses relative to a supplied root. This does not authenticate
  a canonical head, prove receipt inclusion or establish pretransaction
  state after earlier transactions in the same block.
* evm-cleanroom/scripts/rpc is read-only capture tooling with Sepolia
  configuration and receipt support. Still needed are a Foafnaut transport,
  bounded RPC decoding, raw bytes, matching pinned account observations,
  receipt and fee reconciliation, reorg/replacement handling, an independent
  oracle and human-approved submission. Confirm Brave version, network
  availability and actual envelope before a separately approved trial.

## First property

For a reviewed ordinary transfer, approval returns a transaction only on
Sepolia, with the reviewed nonce, sufficient balance for value plus maximum
fee and an unchanged request. Cancellation always refuses. Check the exact
signed bytes and recovered identity against an independent offline vector.

## Offline checkpoint

From formal/lean4 with Lean 4.33.1 on Linux x86-64, run

    lake -d ethereum-wallet build EthereumWallet eth-wallet-sign sepolia-smoke > /tmp/build1722.log 2>&1
    (cd ethereum-wallet && .lake/build/bin/sepolia-smoke)
    (cd ethereum-wallet && python3 scripts/check-runtime.py sepolia-smoke eth-wallet-sign)
    python3 ethereum-wallet/scripts/check-axioms.py /tmp/build1722.log
    (cd ethereum-wallet && .lake/build/bin/eth-wallet-sign tx-vectors --dangerously-enable-variable-time-signing vectors/eest-prague-signing.json --affine 25)

The new 34 build-time checks and compiled smoke test passed. Smoke took
0.65 seconds locally, 6,912,424 bytes, with no previous target to compare.
Neither executable tripped the runtime symbol gate. The existing suite
matched 498 fixtures, refused two as expected and checked 25 affine
recoveries. All 154 wallet theorem reports passed the allowlist.
Sepolia.approve_sound uses no axioms, cancelled uses propext and
rawResult_bound uses propext, Classical.choice and Quot.sound. These
prove approval conditions, cancellation and oversized reply refusal.
Signature correctness, RPC authenticity and human intent are not proved.
Consent is supplied by the caller and needs a one-use trusted UI event.

To reproduce the oracle, use the existing scripts/differential lockfile
with npm ci and Node in that directory, then run the following as an ES
module. Only the public EIP-155 example key is used. Never submit the
fixture. The result is synthetic and has no block or receipt.

```js
import { Common, Hardfork, Sepolia } from '@ethereumjs/common'
import { createFeeMarket1559Tx } from '@ethereumjs/tx'
import { bytesToHex, hexToBytes } from '@ethereumjs/util'
const common = new Common({chain: Sepolia, hardfork: Hardfork.Prague})
const tx = createFeeMarket1559Tx({
  nonce: 7n, gasLimit: 21000n, maxFeePerGas: 3000000000n,
  maxPriorityFeePerGas: 1000000000n, to: '0x' + '35'.repeat(20),
  value: 10000000000000000n
}, {common}).sign(hexToBytes('0x' + '46'.repeat(32)))
console.log(tx.getSenderAddress().toString(), bytesToHex(tx.serialize()),
  bytesToHex(tx.hash()), bytesToHex(tx.getHashedMessageToSign()))
```

EthereumJS 10.1.3 and Lean agreed on all four values in SepoliaTests.
The 21,000 gas profile assumes a plain receiving account. Check account
code (including delegation) before use. No browser path, live transfers,
receipt proofs or full repository gates have been demonstrated here.

## Two-way offline checkpoint on PR #1723

Starting at 2bbf57bae1974d1b998ae839443f1946436f2e99, extend the same
native test with RoundTripTests. The two synthetic accounts use already
public fixture keys. For the inbound oracle call above, replace the
destination with 0x7e5f4552091a69125d5dfcb7b8c2659029395bdf. For the
return call use published scalar 1 padded to 32 bytes, destination
0x9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f, nonce 0 and 9000000000000000
wei. Keep the fee and gas settings. EthereumJS supplied both serialisations
and hashes. Lean recovers both senders and signs the return using the
balance from the first synthetic block. Neither party ran Brave.

| Synthetic block | Alice after (wei) | Bob after (wei) | Gas fee (wei) |
| --- | ---: | ---: | ---: |
| 15 | 20000000000000000 | 0 | — |
| 16 | 9947500000000000 | 10000000000000000 | 52500000000000 |
| 17 | 18947500000000000 | 947500000000000 | 52500000000000 |

Sepolia.observe binds a signed raw reply to the transaction hash in a
receipt. It checks the receipt projection against caller-supplied adjacent
block snapshots and the inclusion block's base fee. A missing receipt
does not establish replacement. Failed transactions credit no value.
A balance or nonce mismatch makes the isolated-transfer comparison
inconclusive. Matching net changes cannot exclude offsetting activity.
The caller must still bind account queries to block hashes and supply
accurate block data. No proof of inclusion, canonicality or finality.

20 additional guards passed. Same local commands as above. Native smoke
took 1.11 s for the extended workload and was 6,956,104 bytes. Both runtime
audits and 155 axiom reports passed. Sepolia.isolated_conserves uses
propext and Quot.sound and proves total balance conservation including
fees conditional on the isolated comparison passing.

The initial PR head failed assurance job 161779055811 on the SVG engine
build's missing Codec.Icc dependency, also tracked by #1627. ImagePNG,
build-engines.sh and the checker are unchanged from the pinned base.
No check is waived.

## Foafnaut form and one-use confirmation

Based on 1dd0db1d5e4d0cf2fd37e1e276f93d7d8cc6828f. From formal/lean4 run

    lake build walletK256
    lake -d ethereum-wallet build EthereumWallet eth-wallet-sign sepolia-smoke sepolia-screen > /tmp/build1722.log 2>&1
    python3 ethereum-wallet/scripts/check-axioms.py /tmp/build1722.log
    (cd ethereum-wallet && python3 scripts/check-runtime.py sepolia-screen sepolia-smoke eth-wallet-sign)
    ethereum-wallet/.lake/build/bin/sepolia-smoke
    python3 ethereum-wallet/scripts/test-sepolia-screen.py
    python3 ethereum-wallet/scripts/sepolia-screen.py

Open the printed loopback URL in Foafnaut. Review the example, cancel,
review again and confirm the offline signature. The form displays Bob's
address, nonce, incoming credit, recipient, amount, maximum debit and
estimated fee. Valid edits get a preview only. The test signer accepts
only the exact published example. On success the displayed balance is
0.0009475 test ETH and the nonce is 1. Stop the server with Ctrl-C.

Lean produces every page, decodes the constrained form and checks the
incoming and return fixtures via the existing compiled paths. The Python
host transports one bounded ASCII request at a time, supplies a fresh
128-bit review token and serves a single local session. A new review
supersedes the old one. The worker stops after 1024 requests. The HTTP
test covers cancellation, stale tokens, replay, a changed amount,
insufficient funds, duplicate fields, oversized bodies and foreign origins.

This is a local test page, outside trusted browser chrome. Other local
programs can access the simulation. There are no private credentials, no
facility to input keys and no outbound RPC. Never connect this test
transport or the variable-time test signer to real secrets. One-use
tokens give no proof of a human gesture or of the host's trustworthiness.
Live use still needs an isolated key boundary and trusted confirmation.

### Observed results

* Lean 4.33.1 Linux x86-64. 69 #1722 guards, 158 package axiom reports
  and three runtime symbol audits passed. Screen.authorised_fixture,
  Screen.cancel_never_signs and Screen.confirm_consumes use only propext,
  Classical.choice and Quot.sound. They constrain the authorisation
  function and state after a confirmation. They do not verify HTTP or
  cryptography. The compiled screen was 6,992,200 bytes. The separate
  smoke test took 1.20 s here versus 1.11 s before, single runs.
* Foafnaut 0.42.0 Linux x86-64 from factoidal-builds release
  build-82b74d3a5f0d-foafnaut-browser-linux-x86_64, engine commit
  82b74d3a5f0d60a5a8ddf8e3e79355536dcda4cd. Archive SHA-256
  6ea0d08575a9590b466a690e39b9053955af1c6432c84a3985f4cf19d4611dc8.
  Verified all 29 files against build-info.json. This prebuilt browser
  predates the wallet branch. No browser binary change is needed.
* Opened the local URL with the release's --url option using Xvfb and
  Mesa software Vulkan. At 1000 by 860, pointer clicks produced four
  Foafnaut form navigations, POST /review, /cancel, /review, /confirm.
  Checked the rendered review, cancellation and result screens. Observed
  a 0.009 test ETH return, 0.0000525 fee and the expected remaining
  balance and nonce. All blocks and receipts are simulated. No Brave
  run, public transaction or finality evidence is claimed.

## Native signing checkpoint

Following f9115dab771a5529431ad0dcd4ba50ef19d51f30, the screen signs
the same fixed example through K256Native. From formal/lean4 use the
form build commands above, then

    ethereum-wallet/.lake/build/bin/sepolia-screen --check-fixtures
    (cd ethereum-wallet && python3 scripts/check-runtime.py sepolia-screen sepolia-smoke eth-wallet-sign)
    python3 ethereum-wallet/scripts/test-sepolia-screen.py

The separate pure test signer remains in sepolia-smoke. The screen has
no fallback on a native refusal. Native.signApproved takes an opaque
K256.SecretKey, checks the reviewed request against the account and
the key's Ethereum address, signs through HACL*, checks the signature
and uses the wallet's checkedRaw and admission recovery before returning
a signed envelope. Only public fixture data crosses the test boundary.
The native test uses two published keys, compares both envelopes and
hashes with EthereumJS and tests cancellation, changed consent, changed
request, wrong key, wrong chain, wrong nonce, insufficient balance and
an edit to the fixed return.

The existing host binding is blob b681e9d010b950aab4b8d9c8db752eab5fe7609c,
the C shim is e3184cefd4241f6556a0fd850aa4b798fb03c0d3 and third_party/hacl
is tree fd1c7e22d14a01cfda2d7b98dc328fcf929d085e. The new walletK256
target archives the 12 existing object jobs needed by that shim. No
additional native library is linked by default. With its archive removed,
the library and pure executables built while sepolia-screen correctly
failed on walletHacl. Restoring it restored the build.

Linux x86-64, GCC 14.2.0 and Lean 4.33.1. Both native transfer directions,
HTTP controls and the Foafnaut 0.42.0 pointer sequence above passed.
The screen grew from 6,992,200 to 7,272,736 bytes. The browser executable
is unchanged. The native fixture check took 1.84 s, the pure smoke
1.19 s in single runs with different checks. All three runtime audits
passed. The wallet C traversal audit found zero rows, cycles or unresolved
csimp entries in 84 files. All 159 wallet axiom reports passed.
Native.signApproved_requires_approval uses propext and Quot.sound. It
proves necessary approval, chain, address, nonce and balance conditions.
It assumes no correctness result for the foreign calls.

Vendored SHA-256 checks, the secret-type gate (2,712 Lean files) and
its self-test passed. The plain C correctness run passed. The full
l4k256-probe build was interrupted during an unrelated dependency.
Linking its two compiled Lean objects against libwalletK256.a with
leanc passed all 13 existing probe cases. This is a focused link test.
Valgrind, full integration and live wallet acceptance remain outstanding.
There is still no secret generation, storage, secure heap erasure,
trusted confirmation surface or transaction submission in this demo.

## Offline RPC replay and comparison

Base a2050948edb6a254830c24b6cd295a633147401d. Reproduce from formal/lean4
with the pinned Lean 4.33.1 toolchain on Linux x86-64.

    lake build walletK256
    lake -d ethereum-wallet build EthereumWallet eth-wallet-sign sepolia-smoke sepolia-screen sepolia-replay > /tmp/build-all1722.log 2>&1
    python3 ethereum-wallet/scripts/test-sepolia-replay.py
    python3 ethereum-wallet/scripts/test-sepolia-screen.py
    ethereum-wallet/.lake/build/bin/sepolia-smoke
    ethereum-wallet/.lake/build/bin/sepolia-screen --check-fixtures
    (cd ethereum-wallet && python3 scripts/check-runtime.py sepolia-replay sepolia-screen sepolia-smoke eth-wallet-sign)
    python3 ethereum-wallet/scripts/check-axioms.py /tmp/build-all1722.log

The [wallet README](../formal/lean4/ethereum-wallet/README.md) describes
the capture format and return codes. Lean emits read-only requests and
uses [EIP-1898](https://eips.ethereum.org/EIPS/eip-1898) block hash
selectors for the balances, sender nonce and account code. It checks the
raw transaction, receipt and the transaction hash at the reported index,
then compares the balances at the observed block and its parent.
The comparison covers the expected transaction, block hashes and heights,
index, status, nonce, gas, fees and absolute balances. It can detect a
different fork or starting balance even with identical net changes.
The offline reader has no transport to external services.

The replay suite took 13.91 s locally. Two fixture directions, 26 negative
or inconclusive cases, five paired cases and the saved-file checks passed.
The saved-file checks include a changed queried address and a moved file
boundary with otherwise identical combined bytes. All four executable
runtime audits, the HTTP test, both signing probes, the hygiene gate and
162 wallet axiom reports passed. The traversal audit found no rows,
cycles or unresolved csimp entries across 86 generated C files. The new
replay executable was 6,852,808 bytes. Screen size stayed 7,272,736 bytes.

Replay.account_params fixes the selector encoding (propext).
Replay.adjacent_pins extracts the parent and height checks (propext,
Quot.sound). Replay.uniqueIndex_member relates the accepted index to a
decoded hash in the supplied list (propext, Classical.choice, Quot.sound).
These statements concern supplied data. There is no header, receipt trie
or canonical chain proof. Fixtures were local and synthetic. Independence
of two providers, public transfers and the live Brave path remain untested.

### Account evidence at both block boundaries

Built on 65c5d8c747b00a859636fc14a63445dbc23ce2d9 using the same Linux
toolchain. The README gives the capture order and reproduction commands.
The offline reader now accepts an explicit `--accounts` mode. A pair of
captures must agree on the roots and account projections, even when the
underlying proof encodings differ. No fallback to unproved balances.

The synthetic EthereumJS oracle constructs a secure account trie at each
of heights 15, 16 and 17. Bob is absent initially. The Lean reader checks
the path at Keccak(address), uses WitnessAdmission to derive the account,
checks the empty code commitment, binds the reported storage commitment
for present leaves and compares the balance and nonce fields. It reads no
storage slots. Absence yields zero balance and nonce. Zero and empty
commitment placeholders are allowed on absence. The path verifier need
only use relevant nodes from the bounded proof.

Replay.checkedPath_success (propext, Quot.sound) shows that acceptance
requires the validator to succeed on a value justified by an MPT path or
the empty root. The theorem does not establish the validator's correctness,
Keccak correctness, consensus or the provenance of the supplied roots.
The overall report retains RPC trust. Receipt and transaction inclusion
proofs and pretransaction execution remain separate obligations.

The oracle regenerated identical JSON with the locked cleanroom packages.
Both directions, the paired proof capture, 18 new refusals and all prior
replay tests passed in 23.95 s locally. The HTTP test, smoke and HACL*
fixtures, four runtime audits and 163 wallet axiom reports passed. The
traversal audit found no rows, cycles or unresolved csimp entries across
87 generated C files. Replay binary size was 6,939,184 bytes. No live
network, wallet creation, signing with private user keys or submission.

### Ordered transaction and receipt paths

Built on b2484ccd20715971f90a6f0f861e75c53e88dd1c. The offline
`--proofs` mode adds a local packet after the 19 read-only exchanges.
See the wallet README for its format. The independent test oracle uses
the same pinned EthereumJS install as the account fixtures. Regeneration
matched the committed vectors. A separate single-entry raw block input
produced the expected packet and a changed header root was refused.

The wallet uses MPT.walk with nibbles of RLP(index). It accepts only
membership. Replay.orderedLookup_path gives a checked path for a returned
value. Replay.includedPair_paths gives both paths at the same index for
the exact signed bytes and encoded receipt. Each uses propext and
Quot.sound. These are path theorems relative to the existing decoder and
hash semantics. They do not prove receipt encoding correctness, trie
normalisation, absence of other transactions or header authenticity.
A preceding receipt is checked for canonical RLP, supported envelope
(legacy or types 1–4), status, counter and outer bloom/log shape.
Earlier log contents are irrelevant to the gas difference and unchecked.

The compiled replay suite passed the previous cases and the new checks
at indices 0, 1 and 128, including both transfer directions, paired
captures, 15 refusals and a changed local request. Cases include two
internally committed preceding receipts with an incorrect gas delta
or unsupported type. Synthetic filler exercises trie shape only. These
fixtures are not executable blocks. The HTTP review test, smoke and
HACL* fixtures, four executable audits, hygiene and all 165 wallet axiom
reports passed. The traversal audit found no rows, cycles or unresolved
csimp entries across 88 generated C files. Replay was 6,963,368 bytes.

No public testnet capture or Brave interaction occurred. Block boundary
proofs do not establish intermediate state. Execution, authentication
of the supplied headers and live evidence remain outstanding.

### Conditional execution of both signed envelopes

Based on 64e88bf5ac3fcfce260d972e02a623cd7201fa5a, same pinned Linux
toolchain. Rebuild the wallet and run scripts/test-sepolia-replay.py
as above. The README describes the new `--execute` capture format.

BlobCall.blockContext fixes chain ID 1 in this checkout. The reader uses
SignedTransaction.admitEntry and CallTransaction.run directly with
11155111. The Cancun profile executes only plain empty-code transfers,
with frame fuel 64 and a positive placeholder blob base fee of one.
The admitted empty code cannot observe that blob value. The execution
context takes prior gas from the preceding proved receipt or zero.
Block gas usage must cover the cumulative counter and fit the gas limit.

The incoming fixture uses parent projections for both users and a
beneficiary absence proof. The return fixture uses three proofs under
an intermediate root distinct from the parent. Neither fixture is a
complete valid block. The projection assumes no relevant pre-block
effects at slot zero and no later change to either user. The reader
does not derive an intermediate commitment from the block prefix,
verify the full state update, check consensus or prove finality.

Both replays and a paired recording passed. Each charged 52,500,000,000,000
wei, comprising a 21,000,000,000,000 wei tip and 31,500,000,000,000 wei
burn. Eleven refusals passed. Independently generated proofs for a wrong
nonce, a balance covering the actual debit but below the required maximum,
and a one-wei recipient discrepancy all failed execution checks. Oracle
regeneration matched. All prior replay cases, HTTP tests, HACL* and smoke
fixtures, hygiene and all four executable audits passed. Replay was
7,551,872 bytes. The traversal audit found zero rows, cycles and unresolved
csimp entries across 89 generated C files. All 166 axiom reports passed.
Replay.checkedRun_executed (propext, Quot.sound) connects acceptance to
the actual engine result, status, fee sum and both account comparisons.
It does not establish EVM correctness or the provenance of the roots.
There was no live wallet interaction, funding or broadcast.

### Linked Foafnaut evidence screens

Based on e927f3fe74fe243692412a8c43363af11443b94e on the pinned Linux
toolchain. The standalone reader and screen now share SepoliaReader.
The screen exchanges only embedded public fixture messages. Startup
executes both signed recordings and checks exact requests, sizes,
envelopes and pinned snapshots. It refuses trailing data and a mismatch
at the shared block. The two captures use the same simulated block 16
response body, fixing the former empty transaction list in the return
capture's parent. Each file is an independent single capture with IDs
starting at 1. These are two directions, not two independent providers.

The new Demo.linked_credit theorem (propext, Quot.sound) extracts root,
address, balance and nonce continuity for the returning user. It is a
projection of the linking predicate. It cannot authenticate a chain.
The embedded return envelope is an already public test vector.
Opening the wallet replays it without signing. Confirmation still
requires the reviewed ticket, and NativeFixture checks the new HACL*
signature against the same published bytes before the page can show
the return result. No real credentials or public network were used.

Following the wallet README, the compiled HTTP test passed, including
stale confirmation after viewing evidence, both hashes, gas, burn, tip
and trust labels. The full replay suite passed, including byte-for-byte
recording regeneration. The ordered oracle regenerated identical vectors.
The smoke and native checks, hygiene, four executable audits and all 167
wallet axiom reports passed. The traversal audit found no rows, cycles
or unresolved csimp entries in 91 generated C files. The screen binary
was 8,070,464 bytes and replay was 7,563,696 bytes.

On the same Foafnaut 0.42.0 Linux build under Xvfb at 1000 × 860, pointer
clicks opened Inspect incoming transfer, returned via browser Back, then
reviewed, cancelled, reviewed and confirmed. The incoming page displayed
block 16 slot 0 and the return page block 17 slot 1. Both displayed the
transaction hash, 21,000 gas, fee split and supplied-root limitation.
The return screen showed 0.0009475 test ETH and nonce 1. This validates
the local page flow only. Stock Brave and a live testnet remain untested.

### Offline transaction status and replacement evidence

Based on 11a8383795181f193e48f4c28825240fcf483315. The supplemental
`--status` reader uses retained signed bytes even if a provider no
longer returns a raw envelope. This is separate from execution replay.
It accepts a candidate only after local decoding, signature recovery,
Sepolia checks and a same-sender, same-nonce comparison. It checks the
candidate receipt and block position and requires the original to
remain absent. The original public signing vector to 0x3535…3535
supplies a different signed payment at Alice's nonce 7. No new key,
signing session or transaction submission was needed.

Rebuild as above and run python3 ethereum-wallet/scripts/test-sepolia-status.py
from formal/lean4. Sixteen observation cases, fourteen refusals and three
paired file checks passed. Coverage includes a failed original, a failed
replacement, pending and unknown transactions, a disappearing or moved
receipt, conflicting or changing heads and a reappearing original.
Finality is an RPC tag observation only. The reader does not verify
ancestry, discover competing transactions or handle zero-value cancellation.
Read the wallet README for the request order and exit statuses.

Replay.Status.competing_nonce and Replay.Status.covered_canonical each use
propext and Quot.sound. They extract the distinct hash, shared sender and
nonce, and the numbered block match and height bound respectively. They
do not establish provider honesty. All 169 wallet axiom reports, runtime
audits, hygiene, native fixtures, HTTP checks and the existing replay
suite passed locally. Traversal found no rows, cycles or unresolved csimp
entries across 92 C files. Replay size was 7,619,032 bytes. The previous
head's assurance job 161808148353 still reports the SVG lab Codec.Icc
link finding. No gate was disabled.

### Prepare a return from an incoming transfer

Based on 6849bf0c81f9c7aa594fb54ab11543d38aec19d9 with the same Linux
toolchain. The new --return mode accepts the expected inbound fields,
return value and caps from the caller. It derives the return direction
from the decoded transfer. The original credit must pass account replay,
successful receipt and isolated delta checks. The caller cannot choose
a different payee. The quote pins balances, nonce and empty-code proofs
between two observations of the same latest block and checks pending
nonce. The README includes a runnable command and the observation limits.

Replay.ReturnPlan.bounded_return uses no axioms. It extracts the reversed
parties, pending nonce and both debit bounds from admissibility. It
does not establish the accuracy of provider replies, absence of pending
transactions, current fees, control of the address or human approval.
No private key or signature is needed for the planner. Only the public
fixture can be signed in the existing offline screen.

Using the locked wallet differential installation and the common and
transaction constructors above, getHashedMessageToSign() for nonce zero,
Alice as recipient and the existing return gas terms matched the two
unsigned Lean hashes for 0.009 and 0.008 test ETH. The test script pins
both values. Four unsigned plans, 21 refusals, an unsuccessful incoming
receipt and two paired cases passed. The existing replay, status, HTTP,
smoke and HACL* cases passed. So did all 170 wallet axiom reports,
hygiene, four runtime audits and traversal across 93 generated C files
with no rows, cycles or unresolved csimp entries. Replay was 7,668,264
bytes and the screen was 8,129,312 bytes.

Rechecked Foafnaut 0.42.0 under Xvfb. The review displayed block 16,
pending nonce zero, 1.5 gwei base fee and a 0.009063 test ETH maximum
debit. Pointer-driven review, cancel, re-review and confirmation ended
on the offline return evidence at nonce one. No live account was created,
funded or used, and nothing was submitted.

### Disposable session control flow, offline verification only

Based on 2d4e3e6df4445d8f4d6f218e1c028013672188c3. The Linux library
entry is unconnected to the CLI and page. The design uses the kernel
random device directly because the pinned Lean IO.getRandomBytes API
does not promise cryptographic security. No production entropy path,
terminal approval or new account was exercised. See the wallet README
for trust assumptions. The session reuses the existing K256.SecretKey
constructor, public-key derivation and signing path. No new primitive,
secret type, vendor change or foreign interface was added.

The compiled --check-fixtures probe replayed the checked inbound payment
and the unsigned return quote. It tried the public invalid scalar examples
zero and n, then the public generator key. Only a fixture acceptance
followed by the matching second chain check and quote yielded the exact
expected signed bytes. Refusals covered cancellation before drawing and
before refreshing, short and invalid samples, a simulated device error,
a different account, wrong chain, pending nonce change and mismatched
request, state and block fields. The HTTP regression checks exact probe
output and refuses attempted creation, signing and submission routes.
Session.finish_bound (propext, Quot.sound) links successful final signing
to consent, the same request, block hash and root, Sepolia network and
sufficient balance. The theorem does not prove entropy, human intent,
host isolation or zeroisation.

Rebuilt on the same Linux toolchain. The native screen was 8,233,992
bytes. All 171 wallet axiom reports passed. Smoke, HTTP tests, four
runtime audits, hygiene, HACL* checksums and the secret-type gate with
its self-tests passed. Traversal found zero rows, cycles or unresolved
csimp entries in 94 generated C files. The existing tests/ct/run.sh
plain and Valgrind runs passed using GCC 14.2.0 on x86-64. Valgrind
3.24.0 used locally unpacked Debian trixie packages, matching glibc
2.41-12+deb13u5 loader and debug symbols, with the test linker's path
and rpath set to the temporary installation. The existing K256 signing
and public-key probes had zero Memcheck errors and both positive controls
were detected. This covers the tested native routines only. It does
not establish whole-session timing or memory security.

### Native submission boundary exercised offline

Extended the session from 1b7e684. A fresh signing result now stays
inside the session until a third, distinct terminal decision. Cancellation
prevents further requests. Changed chain ID, pending nonce or latest
block stops the operation before dispatch. The public generator vector
runs through the same signed return and an in-memory provider. It checks
the exact one-element JSON-RPC params against the independent fixture
bytes. No live transport, terminal approval, account creation or testnet
action was exercised.

The simulation counts requests including failed operations. A timeout,
wrong hash or RPC error after dispatch leaves the local hash uncertain
after one attempt. A matching reply acknowledges only that hash. Tests
also reject duplicate IDs, unexpected IDs, empty, zero and oversized
results. Session.ack_bound links acceptance to a 32-byte local hash and
the parsed response bytes (propext, Classical.choice, Quot.sound). It
does not prove transport behaviour or chain inclusion. The trusted host
must disable retries, redirects and logging. The browser and capture CLI
still have no submission interface. Live review timing remains untested
and the strict same-block policy can expire while the operator reads.

The 179-job local build, fixture and HTTP probes, all four runtime
audits, 172 axiom reports, hygiene and secret-type checks passed.
Traversal found no rows, cycles or unresolved csimp entries in 94 C files.

### Read-only collection and replay

Tested scripts/sepolia_observe.py against the compiled reader from
66d6090 on Linux with the Python standard library HTTPS connection
replaced by an in-memory peer. Both directions produced paired account
proof captures whose offline replay returned identical reports and exit
codes. The unsigned return quote also round-tripped. A missing receipt at
one peer produced disagreement. Wrong chain and duplicate response IDs
stopped at the first request. Redirect, timeout, oversize, compression,
short body, multiline response and write-method tests passed. Existing
capture paths are refused. No sockets, provider credentials, wallets or
live transactions were used. Actual TLS, provider availability, historical
proof support and independence remain unverified.

### Foafnaut review of operator-selected recordings

On 16cc2da plus the viewer scripts, ran test-sepolia-review.py against
the compiled sepolia-replay. It covers the forward quote and reverse
execution, paired agreement and disagreement, a missing receipt, changed
quote head, failed receipt with unexplained balance changes, RPC finality
status, invalid capture refusal and HTTP boundaries. Unrelated provider
fields never reached the page. Only the report goes to the renderer.

Opened the README return example in Linux Foafnaut 0.42.0 under Xvfb
at 1000 × 860. Inspected the top and scrolled view. The saved example
showed a 0.01 test ETH credit, 0.0000525 fee, both balances at blocks 15
and 16, the conditional account evidence and a 0.009 unsigned return
with 0.009063 maximum debit. This uses synthetic recordings only.
The renderer cannot determine capture provenance or chain authenticity.
No live provider or wallet was accessed.

### Stock Brave compatibility check

Audited brave/brave-core at a173236a60802651b331c15223f02393f77618e2
(default branch source, no installed Brave version inferred).

* [Network manager](https://github.com/brave/brave-core/blob/a173236a60802651b331c15223f02393f77618e2/components/brave_wallet/browser/network_manager.cc#L50-L58)
  enables EIP-1559 for Sepolia. Lines 295–313 and 364 register native
  ETH with 18 decimals. The [chain constant](https://github.com/brave/brave-core/blob/a173236a60802651b331c15223f02393f77618e2/components/brave_wallet/common/brave_wallet.mojom#L1535)
  is 0xaa36a7 (11155111).
* [EVM transaction creation](https://github.com/brave/brave-core/blob/a173236a60802651b331c15223f02393f77618e2/components/brave_wallet/browser/eth_tx_manager.cc#L232-L250)
  selects the dynamic fee path on a flagged network. The transaction
  manager accepts a gas limit or requests an estimate. Its native ETH
  [fallback](https://github.com/brave/brave-core/blob/a173236a60802651b331c15223f02393f77618e2/components/brave_wallet/browser/brave_wallet_constants.h#L27)
  is 21000. A successful estimate or user edit can differ.
* [Signing payload](https://github.com/brave/brave-core/blob/a173236a60802651b331c15223f02393f77618e2/components/brave_wallet/browser/eip1559_transaction.cc#L117-L136)
  uses the expected type prefix and RLP fields. The wallet README pins
  the ten historical chain-4 output vectors and reproduction commands.

The native Lean smoke test and the separate EthereumJS 10.1.3 test
agreed for all ten envelopes on decoded fields, signed bytes, hashes and
sender 0xfe3b557e8fb62b89f4916b721be55ceb828dbd73. The Sepolia reader
rejected all ten. Multiple profile fields differ, so this refusal alone
does not isolate the network check. Separate wrong-network tests remain.
The 181-job package build, 172 axiom reports, four runtime checks, hygiene
and secret-type audits passed. Traversal found no rows, cycles or
unresolved csimp entries in 95 generated C files.

[Ethereum's network guide](https://ethereum.org/developers/docs/networks/)
lists Sepolia for application testing. The approved live demonstration
still needs to establish the actual stock version, platform, visible
network, RPC availability and advancing head. Require native ETH between
empty-code accounts, type 2, empty calldata and access list, and gas
limit exactly 21000. If Brave proposes a different profile, record the
difference and stop before approval. Never rewrite captured bytes to fit.
No installed wallet was used and no provider was queried in this check.

### Bidirectional replay of operator-selected evidence

Starting from b2da032, added --journey to sepolia-replay, the capture
host and the Foafnaut viewer. The wallet README gives an offline example.
Ran it in Foafnaut 0.42.0 Linux under Xvfb at 1000 × 860. Inspected
the shared header summary, incoming receipt and scrolled return receipt.
Synthetic amounts were 0.01 and 0.009 test ETH with 0.000105 combined
fees. Bob ended at 0.0009475 and Alice at 0.0189475. No live action.

The new test passed paired agreement, one and fifteen intervening
blocks, source disagreement and 14 refusal cases including conflicting
parent, base fee and transaction position. Journey.linked_budget uses
propext and Quot.sound. It binds the two addresses, debit cap and nonce
and separates a height gap from a shared supplied hash and root. It
does not authenticate either observation. The bidirectional reader
does not replace the separate ordered proof and execution checks.

Local 183-job build, 173 axiom reports, four runtime audits, smoke,
native fixture session and all seven test-sepolia Python suites passed.
Lean hygiene and the secret-type gate passed. The traversal audit found
no rows, cycles or unresolved csimp entries in 96 generated C files.

### Combined Linux regression gate

Ran scripts/check-sepolia.sh on a clean tracked checkout of a02ff0d plus
the gate script (local test revision 82ba30cb838d83704567693dcf0dad3022b440e0).
Linux x86-64, GCC 14.2.0, Lean 4.33.1, Node 24.24.0, Python 3.12.16.
The mismatched expected revision control failed before building. The full
run passed the three Sepolia runtime audits, all seven Python suites, the
native screen and smoke probes, Brave oracle, 173 axiom reports, source
and binary checksums, secret-type gate, hygiene and traversal audit.
The tracked checkout was unchanged on completion. The wallet README
gives the command and evidence layout. These are local offline results.

### Renewed review when a block arrives

The initial same-block rule could terminate the disposable session while
a human read the prompt. The revised native library keeps the account
during at most three reviews per stage. Only a strictly later block can
trigger another review. A prior approval cannot authorize the new quote.
The confirmation text now includes the height. Signing and submission
remain separate, with one signature and at most one dispatch. There is
still no operator entry in the browser or the CLI.

On the synthetic height 16 to 17 transition the estimated fee rose from
52500000000000 to 54600000000000 wei. The second signing decision was
required and the resulting bytes matched the public vector. The simulated
submission test counted two decisions and one dispatch, with no dispatch
on refusal or inconsistent refresh. Tests also exhausted the decision
limit and checked altered amounts, balances, heights and parent links.
Session.renewable_bound uses propext and Quot.sound to bind amount and
other request fields, balance and forward progress. This does not prove
the operator's intent, RPC freshness or chain ancestry.

The local 183-job build, 174 axiom reports, native fixture and HTTP
checks, four runtime audits, hygiene and secret-type checks passed.
Traversal found no rows, cycles or unresolved csimp entries across 96
generated C files. No wallet creation or provider contact occurred.
Real approval timing and the single-use session lifetime remain untested.

### Independent differential check on the same recorded round trip

On 3062a41 plus scripts/differential/sepolia-journey.mjs, EthereumJS
10.1.3 and the compiled Lean reader consumed the same saved responses.
The two public chain-11155111 fixtures matched on both hashes, recovered
senders, recipients, values, nonces, gas, receipt fields and pinned
balances. Effective price was 2500000000 wei per gas for both legs.
Combined fees were 105000000000000 wei. The test used Node 24.24.0.

The two-pair self-test passed 17 controls including changes to gas price,
status, balances, nonce, expected report fields and second-source IDs.
The standalone one-pair invocation reproduced the same report. Separately
checked file digests with Python hashlib. Swapping the two files, changing
the expected return amount or repeating the first IDs for source two
failed with empty stdout. The check-sepolia.sh gate captures the synthetic
report. The wallet README documents the command for external recordings.

This is an independent transaction implementation over common input data.
The second simulated source reuses the same observations. The oracle
does not verify Merkle paths, chain membership or Brave behaviour.
No external RPC or wallet was used.

### Separate offline signing and submission decisions in Foafnaut

Starting from 9141a4a, replaced the screen's direct fixture signature
and immediate receipt with the native session's captured credit and
quote refresh, a signed review page and a separate simulation decision.
The worker holds a one-use action bound to the in-memory peer. The page
cannot select a transport, request another payload or read the envelope.
Only the published example can pass. Nothing is sent to a provider.

Exercised native Foafnaut 0.42.0 Linux under Xvfb at 1000 × 860 with
pointer clicks. Cancelled a review, signed the example, discarded it,
reviewed and signed again, then simulated submission. On the signed page
and after discard Bob still had 0.01 test ETH and nonce 0. The final
recorded receipt showed 0.0009475 and nonce 1. The acknowledgement and
recorded receipt are distinct synthetic checks. The HTTP suite also
rejected cross-stage, stale and reused tickets.

Screen.simulation_requires_ticket and Screen.simulate_consumes cover
the pure action check and state transition (propext, Classical.choice,
Quot.sound). They make no assertion about browser authenticity or key
erasure. The local 183-job build, 176 wallet axiom reports, four runtime
audits, smoke, native screen, HTTP, hygiene and secret-type checks passed.
Traversal found no rows, cycles or unresolved csimp entries in 96 C files.

### Offline terminal decisions in native Foafnaut

On Linux, launch the loopback screen with `--terminal-fixture` as
described in the wallet README. The native worker reads decisions from
the controlling terminal separately from form traffic. Check the signing
digest first, then the signed transaction hash. Each answer covers a
stage, hash suffix, quote height and fresh random challenge. The terminal
remains trusted. Other processes with terminal access can inject input.

Replayed the published example on Foafnaut 0.42.0 Linux x86-64 under
Xvfb at 1000 × 860. Pointer clicks posted /review, /confirm, /simulate.
A pseudo-terminal driver answered only the two offline fixture prompts
for block 16 (signing digest ending e21c51fd, transaction ending b08e44c8).
Foafnaut rendered successful simulated block 17 index 1, 21000 gas at
2.5 gwei, 0.0000525 fee, 0.0009475 remaining test ETH and nonce 1.
No wallet creation, network submission or live evidence.

The new terminal suite passed with piped input, cancellation, stale
answers, cross-stage reuse and a form-supplied answer all refused.
The regular HTTP test, 183-job build, 176 axiom reports, runtime audits,
hygiene, traversal, secret type and smoke checks also passed locally.

### Constructing ordered witnesses from raw exports

Added the offline sepolia_ordered.py path documented in the wallet README.
The native Lean replay binary builds ordered tries from complete raw
transaction and receipt arrays. Its output is untrusted until the existing
proof reader checks both roots, the signed envelope, target receipt and
cumulative gas difference. The host preserves the original 19 account
exchanges byte for byte and requires a successful replay to write a new
capture. No provider access or npm dependencies are needed to do this.

The pinned EthereumJS 10.1.3 test oracle reproduced the existing vectors
and supplied a new 274-entry case with the transfer at index 256.
All four generated packets matched at positions 0, 1, 128 and 256,
including a legacy and a type-3 preceding receipt. The extra entries
exercise trie shape only. These synthetic blocks are not chain history.
Changing either supplied root, changing unrelated raw transaction or
receipt data, reordering entries, malformed framing and output overwrite
were refused. Actual raw exports still need to be obtained separately.

Local Linux build passed (185 jobs), as did the new ordered suite,
existing replay, screen, smoke, native fixtures, four runtime checks,
176 wallet axiom reports, hygiene and secret type gates. Traversal was
clean across 97 C files. No new theorem about trie construction is
claimed. Acceptance uses the existing orderedLookup_path and
includedPair_paths results conditional on supplied roots and Keccak.

### Checking the inclusion header from a raw execution block

The offline sepolia_ordered.py --raw-block path accepts a quoted hex
block and a JSON array of raw receipts. It retains the original child
header in the ordered packet. Use --header-proofs with sepolia-capture.py
or sepolia-review.py to require the retained header. Foafnaut displays
the hash check and the RPC dependency. The wallet README gives the
commands, size limits and field coverage.

Tested 20- and 21-field synthetic headers assembled with the pinned
test-only RLP and Keccak packages. The native reader reproduced their
hashes and ordered packets for positions 0, 1 and 128, including an
additional case with an 8192-byte filler payload outside the target path.
It rejected damaged framing, extra data, changed headers, conflicting
RPC fields and stripped header evidence in strict mode. These cases
exercise extraction and commitments. They are not valid chain history.

RawBlock.bound_commitments relates admission to decoded header fields,
the supplied hash and the three roots (propext, Classical.choice,
Quot.sound). Consensus, fork validity, the expected child hash and
the parent's state root remain unauthenticated. No live node was used.

The 187-job Linux build and 177 axiom reports passed locally. Raw block,
ordered, replay, journey, review, screen, smoke, native fixtures and four
runtime checks passed. Hygiene and secret type checks passed. Traversal
reported no rows, cycles or unresolved csimp entries across 98 C files.

### Binding the pre-transfer state to the inclusion block

The optional --linked replay check reconstructs both execution headers
from the two captured RPC block replies. It ties the parent account proof
root to the parent hash in the child header. The expected child hash still
comes from RPC. This is a consistency check and provides no consensus
or finality evidence. RawBlock.linked_headers states the digest and link
equalities for successful reconstruction. Its reported axioms were
propext, Classical.choice and Quot.sound.

The two-way reader now accepts the same proof or execution mode on each
leg. The builder can require agreement with a primary proof capture when
processing a second source with IDs starting at 101. See the wallet
README for commands. The new offline suite exercised Cancun and Prague
header shapes, two simulated sources, both directions, account proofs,
raw headers, inclusion, execution and the read-only review page. It
refused reused primary IDs, damaged fields and a stripped requestsHash
on the second source's return leg. The provider inputs were synthetic.

Local Linux build passed (187 jobs), with 178 wallet axiom reports,
four native runtime checks, clean hygiene and secret type audits, and
no traversal findings across 98 C files. Linked, raw block, ordered,
replay, journey, review, observer, return, screen, smoke and native
fixture checks passed. No network observations or live wallet actions.

### Checking header hashes through the return session

The native signing session and embedded Foafnaut demo now require linked
incoming headers. They recompute the numbered block and latest header
hashes at quote, refresh and final pre-dispatch checks. The incoming
transaction must remain at its recorded position on numbered and
same-height quote reads. Header hashes alone cannot authenticate a
provider, establish canonicality or prove inclusion from a hash list.
Use --linked --return for this check on unsigned quote recordings.

Replaced repeated-byte block identifiers in the embedded demo with
synthetic hashes from the locked test oracle. The signed transaction
bytes, signing digest, amounts, fees and account balances are unchanged.
Regeneration and trust limits are in the wallet README. Timestamp changes
or a missing target in the numbered or same-height quote reads were
refused. Native fixture tests also rejected changed timestamps after
signing approval and after simulated dispatch approval.

On Foafnaut 0.42.0 Linux x86-64 under Xvfb (1000 × 860), pointer actions
and two offline fixture terminal responses completed review, signing
and simulation. The resulting page showed linked header checks, Bob's
0.0009475 test ETH and nonce 1. Nothing was broadcast.

The Linux 187-job build, 178 axiom reports, four native runtime checks,
hygiene, secret type and traversal audits (98 C files) passed locally.
The independent journey oracle, linked, quote, replay, review, screen,
terminal, smoke and native fixture tests passed.

### Read-only status from a public transaction hash

Added --track to the native reader and recording viewer and track to
the read-only observation adapter. This closes a gap after an uncertain
submission when the operator retains only the hash and expected terms.
No signed payload goes to the provider. The status report omits sender
and nonce on three null lookups. A failed receipt remains a failure even
when the RPC finalized tag covers the block. The existing --status mode
continues to check a supplied competing public transaction.

The local 187-job build and simulated HTTPS tests passed before the
workspace disconnected. The provider tests covered both directions,
two sources, disagreement, absent bytes, pending, failed and unstable
observations, and refusal of a wrong envelope or nonce. The remaining
local regression run was interrupted. Use the PR-head CI results for
the published revision. The new sepolia-track.jsonl example is synthetic.
No live observation or submission took place.

### Diagnosing other activity in the inclusion block

The compiled reader reports signed differences between pinned account
changes and the transfer effect. The isolated_iff proof relates zero
differences, nonce checks and parent funding to the unchanged isolation
test. A mismatch still prevents crediting a return. The review page
separates these checks and leaves the cause unknown.

The independent EthereumJS test compares the new fields for both clean
legs and rejects altered reports. The native replay tests exercise 20
additional cases covering successful and failed receipts in each direction,
including a 256-bit boundary. The viewer tests cover a nonce mismatch
with zero balance differences and a parent funding shortfall.

On native Foafnaut 0.42.0 Linux x86-64 under Xvfb at 1000 × 860,
the synthetic inbound RPC fixture with response 11 decreased by 50 wei,
12 increased by 20 wei and 13 set to 0x9 displayed receipt success,
sender nonce 7 to 9, sender −50 and recipient 20 wei. No live observation,
account creation or submission was used.

### Collect both transfers as one read-only operation

The journey mode of sepolia_observe.py feeds the compiled Lean reader
with linked header checks, alternating inbound and return on each
provider. A second provider starts at ID 101 on each leg. The transport
remains read-only. The files can go directly to the recording viewer
and the independent EthereumJS oracle in source then direction order.
See the README section “Collect and review both directions”.

Offline HTTPS simulation covered one and two providers. The test checks
every request and replays the exact resulting files. On the second
provider's return leg a wrong chain, altered header, missing receipt or
invalid proof aborted without publishing a capture directory. A different
self-consistent block at height 17 produced two conflicting reports,
exit 2 and a refusal from the independent comparator.

Foafnaut 0.42.0 on Linux x86-64 (Xvfb, 1000 × 860) displayed the two
block hashes above the detailed recordings and identified Bob to Alice
as the disputed direction. This used the synthetic fork case from
scripts/test-sepolia-observe.py. All provider responses were simulated.
No account, funding, submission, live read or real Brave session.

### Terminal rehearsal lifetime

The Linux terminal fixture host stops after five minutes idle or 120
seconds awaiting a worker response, including the terminal decision.
It stops and waits for the worker on hangup, interrupt or termination.
Both host and worker inherit a zero hard limit on regular core files.
This does not address piped crash collectors, swap, memory erasure or
an uncatchable kill of the host. Only published fixtures are enabled.

The terminal regression uses a real pseudo-terminal and the compiled
Lean worker. It shortens the deadlines inside the test process, leaves
a signed fixture idle, leaves a signing challenge unanswered and sends
SIGTERM and SIGHUP to the parent alone during the simulation prompt.
It checks both processes' core limits and confirms that the worker is
gone when the parent exits. Neither a live host nor a wallet is used.

### Compare the reviewed return with the signed transfer

The unsigned viewer now shows the gas limit, tip cap, fee cap and
signing hash. The compiled reader recomputes both signing hashes from
the admitted transfers. A journey can require the return signing hash
saved at review, with the signed transaction hash still independently
required. EthereumJS checks both hashes on both legs. The signing
hash excludes the signature, sender and quote block. A match cannot
establish a person's consent. See "Review both directions together"
in the wallet README for the exact offline command.

The test increased only the cap from 3000000000 to 3000000001 wei per
gas. The estimated fee was unchanged but the reviewed digest changed
and the reader refused the return. Supplying the signed transaction hash
in that slot, truncated data or non-hex data also failed. An unbound
report carries no match claim.

On Linux x86-64 under Xvfb, Foafnaut 0.42.0 rendered the linked paired
execution recordings with the independent example digest, displayed
the return match and disclaimed consent. These are synthetic fixtures.
No account creation, live access or submission took place.

### External gas limits and actual charges

Stock Brave 1.101.68 can request an estimate for ordinary ETH sends.
The signed limit can exceed the 21,000 gas actually consumed. The
reader now preserves the signed limit through admission, pending nonce
tracking, signing hash reconstruction, proof verification and execution.
A higher limit requires a sufficient block gas limit and the full
maximum funding at the parent. Fees and both legs' deltas use 21,000
gas at the effective price. The paired return still requires exactly
21,000. The approved_gas theorem proves this limit for signing approval.

Run scripts/test-sepolia-linked.py from the wallet package with the
locked oracle installed. The new case uses the public EIP-155 example
key and synthetic headers. EthereumJS produced transaction hash
0xef438557a519a5bea66a03c4a7273430f5e07c4c1439dd674eb0ab392223f02a.
Lean execution and the independent comparator agreed on 30,000 signed,
21,000 charged at 2.5 gwei, 0.0000525 test ETH fee and 0.000105 combined.
A receipt claiming 30,000 gas used failed. The maximum funding boundary
passed exactly and was inconclusive one wei below. A missing or lower
block limit was refused. Foafnaut 0.42.0 Linux x86-64 under Xvfb at
1000 × 860 displayed the distinct limit and usage with both hashes.
No Brave wallet operation, live provider, funding or broadcast.

### Distinguish a replacement from payment to Bob

At 8b7da61 the status page showed the original recipient immediately
above a competing transaction's receipt. The two hashes differed but
the replacement recipient was missing. The Lean status reader now
reports the recipient and amount from the checked competing envelope
only when the replacement survives the placement and receipt rechecks.
Foafnaut labels its receipt separately. RPC observations cannot establish
canonicality or a balance change. The existing competing_nonce theorem
covers hash difference, common sender and nonce. The display is tested.

Run python3 ethereum-wallet/scripts/test-sepolia-status.py from formal/lean4
after building sepolia-replay. The 17 cases include the independent
EthereumJS one-wei example at nonce 7. The original requested 0.01 test
ETH to Bob. The replacement specified a different address and one wei.
All 14 refusals and four paired comparisons passed. No live calls.

Native Foafnaut 0.42.0 Linux under Xvfb at 1000 × 860 showed both
addresses and the separately labelled successful and failed replacement
receipts using the equal-value examples. For the failed case, the first
native-html-checked idle observation was at 2827 ms before and 3485 ms
after in single runs under variable build load. These are not benchmarks.
The browser binary did not change. The Linux replay binary grew from
7,816,728 to 7,817,800 bytes.

### Amsterdam header compatibility on saved Sepolia blocks

At a148fd96b5950ecb5d0d73643dc49f4c5a8ff356 the wallet stopped at
requestsHash. The saved pair in formal/lean4/evm-cleanroom/scripts/rpc/evidence/
ethereum-sepolia-12191766-swaprouter02-factory.json (blob
a3ea5a1a4a2c118a32e92c9aeee7c05c4f2a9de2) includes the block access list
commitment and slot. The field definitions are in
[EIP-7928](https://eips.ethereum.org/EIPS/eip-7928) and
[EIP-7843](https://eips.ethereum.org/EIPS/eip-7843).
Encoding only the first 21 fields of the child with the locked Node
RLP and Keccak tools produced 0x7df8875906a9d47755898cba04e40743237969f66a8a762690db1d6529442e7d.
Including both extension fields reproduced the provider hashes in both
the independent calculation and the compiled Lean reader.

* 12191765 0x9f73cc7f4e2d5406aa2f270b89b8447e017c205e207bee77e56ddf9516b93ae4
* 12191766 0x85c55d7b39f6502ded5488a1f5b717ba49a9ab9bf83a88603dc88e2f42bea255

Run python3 ethereum-wallet/scripts/test-sepolia-linked.py from formal/lean4
after the usual build and oracle installation. The new header-pair check
uses the saved provider assertions only. Separately, the synthetic two-way
test uses 23-field headers, raw header and receipt paths, account proofs,
and the EthereumJS transaction comparison. Native Foafnaut 0.42.0 on Linux
under Xvfb rendered the recorded round trip with 0.000105 total test ETH
fees. The negative tests cover altered or incomplete extensions, uint64
overflow, nonminimal quantities, reversed order and trailing bytes.

RawBlock.extended_layout proves that accepting the 23-field layout requires
exact reconstruction and both extension keys. The existing linked_headers
theorem binds the two hashes. Neither proves the fork rules, block access
list contents, canonicality or finality. The saved pair provides no
Brave transfer evidence. No network or wallet action was performed.

The replay executable grew from 7,817,800 to 7,824,552 bytes. Median of
three runs on the original two-leg header-proof fixture was 399 ms on
the previous combined #1694 tree and 362 ms on the updated wallet tree.
The different EVM baselines and small sample preclude a speed claim.

### System ETH transfer receipts

The first header-only measurement above preceded the log change. The
replay executable with both changes is 7,841,168 bytes. The linked test
now constructs one [EIP-7708](https://eips.ethereum.org/EIPS/eip-7708)
system log per successful synthetic Amsterdam payment. A locked Node
test oracle independently encodes the type-2 receipt, bloom and the
one- or two-leaf trie. Lean checks the signed terms against the log
and rebuilds the receipt for the supplied trie path. The raw Ethereum
transaction, account evidence and gas checks are unchanged.

The linked suite exercises both header proofs and the limited execution
model. Ten refusals cover missing and extra logs, a changed emitter,
removed flag, signature topic, sender, recipient, value, bloom and
receipt proof. The logMatches_transfer theorem proves that the checked
fields agree with the request (propext and Quot.sound). It assumes the
guard passed. It does not prove the bloom algorithm or the protocol.
The transfer log is checked separately from the Cancun state projection.
No live receipt or evidence of full Amsterdam execution is claimed.
