# Ethereum wallet (Lean 4)

> EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.

Repository-owned Lean 4 transaction and ABI encoding, a pure test signer
and a native HACL* signing interface. It is a stand-alone Lake package,
like `../evm-cleanroom` and `../ethereum-consensus`.

Goal and constraints: [issue 725](https://github.com/danbri/factoidal-core/issues/725)
(independent implementation; reference libraries only as test oracles).

| Area | Modules |
|---|---|
| Transactions and signing | `EthereumWallet/Tx*`, `EthereumWallet/Sign*` |
| Native Sepolia signing (opaque key, no keystore) | `EthereumWallet/SepoliaNative.lean`, `../L4Factoidal/Crypto/K256Native.lean` |
| ABI, EIP-712, contract calls | `EthereumWallet/Abi*`, `EthereumWallet/Eip712*`, `EthereumWallet/Calls*` |

Nothing in this package submits transactions to a public network.

## Offline Foafnaut demo (#1722)

From `formal/lean4` with the pinned toolchain on Linux x86-64, run

```sh
lake build walletK256
lake -d ethereum-wallet build EthereumWallet sepolia-screen sepolia-smoke
ethereum-wallet/.lake/build/bin/sepolia-smoke
ethereum-wallet/.lake/build/bin/sepolia-screen --check-fixtures
python3 ethereum-wallet/scripts/test-sepolia-screen.py
python3 ethereum-wallet/scripts/sepolia-screen.py
```

Open the printed loopback URL in Foafnaut. Choose **Inspect incoming
transfer** to see Alice's transaction hash, receipt, gas, burned fee and
tip. Return to the wallet, review the example, then cancel or confirm the
offline signature. The signed page shows the transaction hash with Bob's
original balance and nonce. Choose **Discard signed transfer** to cancel
or **Simulate submission** to check the simulated acknowledgement and
show the recorded result. Each decision requires its own single-use
ticket. Any intervening form request that reaches the worker discards
the pending action.

To rehearse a second decision outside the page, stop the server and run
the following from a Linux terminal in `formal/lean4`.

```sh
python3 ethereum-wallet/scripts/test-sepolia-terminal.py
python3 ethereum-wallet/scripts/sepolia-screen.py --terminal-fixture
```

Open the new URL and review the example. After clicking **Confirm offline
signature**, check the accounts, amount, fees, block and signing hash in
the launch terminal. Type the complete displayed TEST SIGN line there.
**Simulate submission** asks separately for TEST SIMULATE against the
signed transaction hash. Any other line cancels. In terminal mode the
host ends the rehearsal after five idle minutes, including while a signed
fixture awaits its next action. A request handed to the worker has a
120-second deadline including the terminal decision. Restart to try again.
The host handles terminal hangup, interrupt and termination by stopping
and reaping the worker. It sets both Linux core size limits to zero before
starting the worker. This does not prevent a system crash collector from
piping a dump, guarantee erasure or handle an uncatchable host kill.
Each prompt adds a fresh random 32-bit suffix to discourage stale answers.
The page receives neither challenge. A process with terminal access can
still read or inject input. This exercises the approval interface only.

The program uses **public fixtures only**. Never fund these addresses.
The browser receives HTML without a key input or signed envelope.
Edited values can only be previewed.

Before serving the form, the compiled screen replays two embedded
synthetic recordings in execution mode. It checks both envelopes against
the published examples and requires the incoming block and return parent
to agree on the state root and both users' balances and nonces. The
execution checks use supplied roots. These fixtures provide no evidence
of a live Brave transaction or finality. Inspecting the incoming transfer
invalidates any pending review.

To regenerate the recordings from the existing local vectors, run
`python3 ethereum-wallet/scripts/sepolia_fixtures.py` from `formal/lean4`
before rebuilding. The replay tests compare the four JSONL files byte for
byte against the generated messages. No external RPC or npm install is
needed to assemble these files. The synthetic headers come from
`vectors/sepolia-headers.json`. To independently reproduce the file with
the existing locked test oracle installed, run the following from the
wallet package.

```sh
python3 scripts/sepolia_headers.py | cmp - vectors/sepolia-headers.json
```

The demo requires header reconstruction for both transfers and all
return quotes. The header hashes are synthetic. The fixture exercises
specific commitments and contains filler data outside the target
transfers. It cannot demonstrate validity of entire blocks.

The screen uses the session's captured credit, refreshed quote and
K256Native HACL* signing path with a fixed public key. Lean checks
the reviewed payload and signature, encodes the transaction and
recovers the sender. The worker retains an action bound to an in-memory
peer. Simulation rechecks the chain ID, nonce and head. The peer accepts
only the exact published raw transaction request and returns the known
hash. No live host callback can be selected through the form. The receipt
is a separate synthetic recording checked at startup. Discarding a
signature drops the pending action and makes no claim of memory erasure.
The separate sepolia-smoke executable
keeps the pure signer as an independent test. Build the parent archive before
the screen each time to pick up native changes. The ordinary wallet library
and pure signing tests do not need the archive.

This is a local test page. Live key storage, secure erasure, trusted browser
confirmation, broadcast and chain authentication remain open. See the
[worknote](../../../docs/20261228-ethereum-sepolia-wallet.md) for evidence.

### Inspect a saved transfer in Foafnaut

Build sepolia-replay and run the following from `formal/lean4` for an
offline example. Open the printed loopback URL in Foafnaut. Stop the
server with Ctrl-C. The URL grants access to the report to local users
who learn it. Keep it private, including browser history and screenshots.

```sh
python3 ethereum-wallet/scripts/test-sepolia-review.py
python3 ethereum-wallet/scripts/sepolia-review.py --linked --return \
  9000000000000000 1000000000 3000000000 \
  0x0cc7ff5716e3af61a50b83250287265ef9bb6a42c439590ad7bce8e2aab0f2b7 \
  0x9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f \
  0x7e5f4552091a69125d5dfcb7b8c2659029395bdf \
  10000000000000000 ethereum-wallet/vectors/sepolia-return.jsonl
```

The viewer accepts the same arguments as sepolia-capture.py, including
one or two recording paths. For example, use `--accounts`, the four
expected fields and the observer's 1.jsonl and 2.jsonl paths to compare
two recordings of one transfer. Check each direction separately. Supply
expected values independently of the captures.

The server starts only after the compiled Lean reader finishes. Python
formats its report once, with exact decimal units. Failed receipts,
unexplained balance changes and differing reports remain visible. A
disagreement suppresses the unsigned quote. Malformed evidence cannot
start the page. Status records show provider observations only. No page
input selects files, contacts a provider or requests a signature. This
separate viewer has no form or link into the fixture signer.

## ABI, EIP-712 and contract calls

`EthereumWallet/Abi` is the Solidity ABI: type grammar, encoding, a strict
decoder that accepts only canonical encodings (`decodeArgsAt_sound`,
`decodeArgs_encodeArgs`), selectors, calldata and event logs.
`EthereumWallet/Eip712` is a bounded JSON reader, EIP-712 typed data and the
EIP-191 `personal_sign` digest. `EthereumWallet/Calls` has builders and
"what this does" summaries for ERC-20, ERC-721, WETH9, Uniswap v3
SwapRouter02 and Permit2, pinned mainnet and Sepolia addresses with their
sources, and `CREATE`/`CREATE2` address prediction.

```
lake build EthereumWallet.AbiAxioms wallet-abi-vectors
.lake/build/bin/wallet-abi-vectors builtin --dangerously-enable-pure-keccak-on-messages
.lake/build/bin/wallet-abi-vectors bench 2000
```

The flag accepts, for this test tool only, that message data is hashed by the
pure Lean Keccak-256 (see `skills/lean-risk-flags`). Differential cases come
from `scripts/abi-oracle` (ethers and viem, test oracles only; CI runs them).
Design note and the list of warnings:
`docs/designissues/2026-11-27-wallet-misleading-signing-cases.md`.

## Transactions and signing

| Module | What |
|---|---|
| `Tx.lean` | unsigned transactions of kinds 0 to 4, RLP encoding, signing payload and hash, signed envelope, EIP-7702 authorization hash, admission rules |
| `SignSecp.lean` | secret-scalar base multiplication on the shared secp256k1 arithmetic, verification, addresses, the timing risk token |
| `SignRfc6979.lean` | RFC 6979 nonces on HMAC-SHA-256 |
| `Sign.lean` | `signHash`: ECDSA, low `s`, recovery self-check |
| `TxDecode.lean` | reading a signed transaction back through the admission decoder |
| `TxSign.lean` | `signTransaction`, `signAuthorization`, round-trip theorems |
| `SignTests.lean` | build-time `#guard` tests |
| `SignMain.lean` | the `eth-wallet-sign` tool: sign JSON with a test key, vector suites, timing |

The pure test signer is **variable-time**; callers pass `Risk.Accepted .variableTimeSigning`.
What is proved, what is tested, and the timing analysis:
[design record](../../../docs/designissues/2026-11-27-ethereum-wallet-signing.md).

Reused in place (see `lakefile.toml`): `EVMCleanroom.CanonicalRLP`, `Keccak`,
`SignedTransaction`, `Precompiles.Secp256k1` from `../evm-cleanroom`;
`L4Factoidal.Crypto.SHA2` and `Hmac`.

```sh
lake build EthereumWallet eth-wallet-sign
R=--dangerously-enable-variable-time-signing
# The key below is the published EIP-155 example key. Never use a key that holds funds.
.lake/build/bin/eth-wallet-sign sign $R --test-key-hex 4646464646464646464646464646464646464646464646464646464646464646 tx.json
.lake/build/bin/eth-wallet-sign tx-vectors $R vectors/eest-prague-signing.json --affine 25
.lake/build/bin/eth-wallet-sign rfc6979-vectors $R ../../../third_party/bitcoinjs-lib-fixtures/ecdsa.json
.lake/build/bin/eth-wallet-sign wycheproof ../../../third_party/wycheproof/ecdsa_secp256k1_sha256_p1363_test.json
.lake/build/bin/eth-wallet-sign bench $R 300
```

`tx.json` uses the JSON-RPC field names: `type`, `chainId`, `nonce`, `gasPrice`
or `maxFeePerGas` and `maxPriorityFeePerGas`, `gas`, `to`, `value`, `input`,
`accessList`, `maxFeePerBlobGas`, `blobVersionedHashes`, `authorizationList`.

CI: `.github/workflows/ethereum-wallet.yml`. Each area lists its theorems in
`scripts/theorems/<area>.txt` for the axiom audit and adds its steps in its
own block of the workflow.

## Read-only capture comparison (#1722)

Run these offline checks from `formal/lean4`. The replay tool does not need
the HACL* archive or a private key.

```sh
lake -d ethereum-wallet build EthereumWallet sepolia-replay
python3 ethereum-wallet/scripts/test-sepolia-replay.py
```

To replay previously saved public RPC messages, supply the expected hash,
sender, recipient and decimal amount in wei independently of the replies.
The second capture is optional.

```sh
python3 ethereum-wallet/scripts/sepolia-capture.py "$HASH" "$FROM" "$TO" "$WEI" first.jsonl second.jsonl
```

A recording alternates each exact compact request line emitted by
`sepolia-replay` with one UTF-8 response line, LF terminated. Keep the
original request IDs. Files contain only these messages, never HTTP headers,
provider URLs, credentials or key material. The host checks the request
bytes and file boundaries before printing the result. It has no networking.

* For a single capture the binary takes the same four expected values.
  For two, prepend `--compare`. Each request is a line on stdout. Supply
  the reply on stdin as four bytes of unsigned big-endian length followed
  by that many JSON bytes. The marker `{"capture":2}` starts the second
  stream and needs no response. The last line is the report.
* IDs 1–5 identify chain, raw envelope, receipt, inclusion block and parent.
  IDs 6–10 then 11–15 read sender balance, recipient balance, sender nonce
  and both code values at the parent and child respectively. The second
  capture adds 100 to each ID. A null receipt ends that stream at ID 3.
* Exit 0 means successful inclusion and matching isolated balance changes
  in the supplied observations, with equal reports if compared. Exit 2
  indicates missing receipt, failure, inconclusive deltas or disagreement.
  Exit 1 means the evidence was refused. Neither a missing receipt nor a
  same-height fork establishes transaction replacement.
* Included reports give `senderResidualWei` and `recipientResidualWei` as
  signed decimal strings. Each is the observed balance change minus the
  expected effect of this transfer. The sender pays the fee even on failure.
  Only success moves the requested value. Positive amounts indicate extra
  net credits and negative amounts indicate extra net debits. Zero can hide
  offsetting activity. Neither cause nor attribution follows from the pins.
* `nonceMatches` requires the signed nonce at the parent and its successor
  at the child. `parentCoversMaxDebit` compares the starting balance to the
  value plus the gas limit times the fee cap. The existing `balancesAgree`
  flag requires both checks and zero residuals, proved by `isolated_iff`.
  Review inconclusive legs individually. They cannot authorize a return.
* Only simple type-2 transfers using 21,000 gas with empty account code at
  the observed blocks are supported. An external wallet can sign a higher
  limit. In that case the reader requires the inclusion block's gas limit
  and rejects a transaction limit above it. The report preserves the
  signed limit as a decimal string in `gasLimit`. Funding checks use that
  full limit at the fee cap. Fees use the receipt's checked `gasUsed` at
  the effective price. Neither the signer nor the paired return accepts
  a limit other than 21,000. The reader requires raw transaction
  bytes, block hash lists and EIP-1898 account queries. A provider that
  lacks a method cannot silently fall back to a moving tag. JSON response
  limits are 256 KiB for a block, 8 KiB for a receipt, 2 KiB for raw data
  and 512 bytes for other calls.

The report is labelled `rpc-only`. Comparing identical recordings does not
establish that the providers were independent. The tool checks selected
fields, not every field of a block or receipt. It cannot authenticate
canonicality, reconstruct intra-block state or prove inclusion or finality.

### Optional account proofs

Use `python3 ethereum-wallet/scripts/sepolia-capture.py --accounts "$HASH" "$FROM" "$TO" "$WEI" first.jsonl second.jsonl`
for recordings with EIP-1186 evidence. Pass `--accounts` before any
`--compare` flag on the binary. IDs 16–19 request `eth_getProof` for
sender then recipient at the parent, followed by both at the inclusion
block. The requests use empty storage key lists and canonical block hash
selectors. Each proof response is limited to 128 KiB. Missing receipts,
incomplete proof sets and invalid witnesses give exit 1 in this mode.

The `accountEvidence` object names each supplied state root and reports
presence and recipient nonce alongside the ordinary snapshot values.
The verified balances and nonces are conditional on those roots. The
overall observation remains `rpc-only`. Even valid proofs at both block
boundaries do not establish the state immediately before a transaction
in the middle of a block.

The replay tests use committed synthetic proofs. To check their derivation
with the test-only oracle, use the existing locked install under
`evm-cleanroom/scripts/differential` and run from `formal/lean4`:

```sh
node ethereum-wallet/scripts/sepolia-witness-vectors.mjs | cmp - ethereum-wallet/vectors/sepolia-witnesses.json
python3 ethereum-wallet/scripts/test-sepolia-replay.py
```

### Transaction and receipt inclusion

Use `--proofs` in place of `--accounts` to require all four account proofs
and verify ordered trie inclusion. The final pair of lines in each file
is local evidence. Never send the local request to an RPC endpoint.

```json
{"local":"ordered-proofs","blockHash":"0x…","index":1}
{"transactionProof":["0x…"],"receiptProof":["0x…"],"previousProof":["0x…"]}
```

Use the exact request emitted by the reader and a single JSON response
line of at most 256 KiB. Each array contains complete hex-encoded trie
nodes at the RLP-encoded position. Use an empty previousProof at index
zero. Otherwise supply the path to the preceding receipt under the same
receiptsRoot. Each path is limited to 128 nodes of at most 4096 bytes
each. Some preceding receipts with large logs will exceed the limit.
A refusal leaves the evidence unverified.

The captured child header must supply transactionsRoot and receiptsRoot.
The target type-2 receipt must include cumulativeGasUsed. Before the
Amsterdam extension, or on failure, the proof path requires an empty
logs array and zero 256-byte logsBloom. With blockAccessListHash present,
a successful payment must have exactly one EIP-7708 system log. Lean
checks the emitter, Transfer signature, padded sender and recipient,
amount, exact receipt bloom and containment in the block bloom. It
rejects removed logs. The flag systemTransferLogChecked records this
comparison. It does not authenticate the log. Inclusion mode also
rebuilds the receipt bytes and checks them against the supplied root.
The report includes the roots and
the two cumulative counters as decimal strings in inclusionEvidence.
The reader checks the exact signed bytes and reconstructed typed receipt
at the same index and compares the gas difference to the RPC gasUsed.
Effective price still depends on the supplied base fee. Overall trust
remains rpc-only until the header and canonical chain are authenticated.

#### Building the paths locally

Given an existing primary account capture (IDs 1–19) and a complete
public block export, run from `formal/lean4` with a fresh output path.

```sh
python3 ethereum-wallet/scripts/sepolia_ordered.py "$HASH" "$FROM" "$TO" "$WEI" accounts.jsonl transactions.json receipts.json proofs.jsonl
python3 ethereum-wallet/scripts/sepolia-capture.py --proofs "$HASH" "$FROM" "$TO" "$WEI" proofs.jsonl
python3 ethereum-wallet/scripts/test-sepolia-ordered.py
```

Each input JSON file is an array of 0x-prefixed hex strings in block
order, one raw trie value per transaction or receipt. Keep the type byte
on typed values. Legacy values include the RLP list prefix. Omit blob
sidecars. A list of transaction hashes or decoded RPC receipts is
insufficient. Obtain these exports separately. The observer does not
collect the full block body.

The host frames the two arrays for the offline Lean `--ordered` builder.
The builder groups RLP index keys bottom up and retains the transaction,
receipt and preceding receipt paths. Its output alone is unchecked.
The host appends the packet to an unchanged copy of the capture and
runs the ordinary Lean `--proofs` reader before creating the output file.
This checks inclusion against the captured roots. It does not authenticate
the header, validate every other transaction or compare unrelated hashes
to the RPC hash list. Preserve the exports for reproducibility.

Bounds are 4096 entries per array, 9 MiB per JSON file, 256 KiB per
decoded value and 4 MiB of decoded data combined. The existing proof
node, packet and capture limits still apply. The builder timeout is
120 seconds. Limit failures leave the evidence unverified.

#### Raw execution block and child header

If the node export contains a single RLP-encoded execution block, use
`--raw-block`. Save its JSON result value (a quoted 0x hex string) in
block.json and the corresponding array of raw receipt strings in
receipts.json. Omit JSON-RPC wrappers. These files must already exist.
From `formal/lean4` run

```sh
python3 ethereum-wallet/scripts/sepolia_ordered.py --raw-block "$HASH" "$FROM" "$TO" "$WEI" accounts.jsonl block.json receipts.json bound.jsonl
python3 ethereum-wallet/scripts/sepolia-capture.py --header-proofs "$HASH" "$FROM" "$TO" "$WEI" bound.jsonl
```

Use a four-item block with header, transactions, empty ommers and
withdrawals. Lean keeps the full legacy transaction list encoding and
removes the outer RLP byte-string wrapper from typed transactions.
The 4 MiB limit here covers the entire decoded block plus receipts.
The 4096-byte node limit applies to retained proofs and the header.
Large unrelated transactions need not fit in a proof node.

The final local packet retains `headerRlp`. Use `--header-proofs` to
require it on replay. Ordinary `--proofs` and `--execute` also check
the header if present, but allow older recordings without it. For
20- or 21-field headers, Lean recomputes the child header hash and
checks the parent hash, block number, state, transaction and receipt
roots, miner, bloom, mixHash, timestamp, gas limit, gas used and base
fee against the capture. The report adds `childHeaderHashChecked` on
success. The earlier `--accounts` capture must include those fields.
For a 23-field Amsterdam header, Lean also requires the entire
reconstructed header to equal the raw bytes. Older raw layouts reject
either Amsterdam extension field.

The trust label remains `rpc-only`. The provider still supplies the
expected hash. The reader does not authenticate the parent state root,
check consensus or fork validity, verify withdrawals, or establish
canonicality or finality. Retain the original public exports to repeat
the extraction. Neither the raw block nor the receipt export is fetched
by this command.

#### Reconstructing both headers

Prefix `--accounts`, `--proofs`, `--header-proofs`, `--execute`, `--return` or
`--journey` with `--linked` to require reconstruction of the parent
and inclusion headers from the existing two block responses. This
requires full Cancun, Prague or Amsterdam header fields. Some older offline
examples omit fields. Run `python3 scripts/test-sepolia-linked.py`
in the wallet package with the locked test dependencies for complete
synthetic recordings.

The Amsterdam layout appends a 32-byte `blockAccessListHash` and a
uint64 `slotNumber` after `requestsHash`. Supply all three together.
The reader binds these fields to the hash. It does not verify the block
access list, consensus slot, fork activation or Amsterdam execution rules.
`--execute` retains the limited Cancun replay described below.

To check a saved adjacent pair without a wallet or a transaction, pass
two length-prefixed UTF-8 JSON block objects to `sepolia-replay --header-pair`.
Parent first, four-byte big-endian lengths, at most 262144 bytes each,
then EOF. Use the block objects themselves without JSON-RPC wrappers.
The report gives both hashes and the child height with trust label
`supplied-headers`. It establishes neither the network nor a transaction
list. The linked test above exercises this with saved Sepolia blocks
12191765 and 12191766, separately from its synthetic payment examples.

Lean RLP-encodes the headers, hashes each and requires the computed
parent hash to equal the inclusion header's parentHash. Both account
proof roots and the inclusion block's fee inputs are now tied to the
same RPC-supplied child hash. Look for `linkedHeaderHashesChecked` on
each transfer. This does not authenticate the child hash or establish
a canonical history. In particular, two providers may share a backend.
Account mode still depends on RPC for transaction and receipt inclusion.

From the wallet package, these commands use already saved files. For
a second source, preserve its original IDs starting at 101 and specify
the first proof recording with `--compare-with`. The builder will write
the second proof recording only after the two reports agree.

```sh
python3 scripts/sepolia-capture.py --linked --accounts "$HASH" "$FROM" "$TO" "$WEI" 1.jsonl 2.jsonl
python3 scripts/sepolia_ordered.py --linked --raw-block "$HASH" "$FROM" "$TO" "$WEI" 1.jsonl block1.json receipts1.json first.jsonl
python3 scripts/sepolia_ordered.py --linked --raw-block --compare-with first.jsonl "$HASH" "$FROM" "$TO" "$WEI" 2.jsonl block2.json receipts2.json second.jsonl
```

#### Independent test oracle

For independent offline testing the pinned cleanroom EthereumJS oracle
can generate a packet from a local JSON object with an integer `index`,
`roots` containing both header roots, and arrays `transactions` and
`receipts` containing **all** raw hex trie values in block order (include
the type byte for typed values). Use public test data only. It checks
both roots before printing the packet. Run from `formal/lean4` with the
same test-only installation used for account vectors.

```sh
node ethereum-wallet/scripts/sepolia-ordered-oracle.mjs | cmp - ethereum-wallet/vectors/sepolia-ordered.json
node ethereum-wallet/scripts/sepolia-ordered-oracle.mjs block.json
python3 ethereum-wallet/scripts/sepolia-capture.py --proofs "$HASH" "$FROM" "$TO" "$WEI" first.jsonl second.jsonl
```

### Conditional signed execution

Use `--execute` instead of `--proofs` to require all of the above plus a
local Lean replay. The child header also supplies miner, timestamp,
gasLimit, gasUsed and mixHash. One more request follows the ordered proofs.

* At index zero the reader asks for the beneficiary's eth_getProof at
  the parent hash (ID 20 or 120). All three accounts use that parent
  state root. This assumes pre-block system operations left these
  particular accounts unchanged.
* At other indices the request is local. Supply an independently obtained
  intermediate root and the three EIP-1186 result objects for that state.
  No provider URL, private key or RPC credentials belong in the capture.

```json
{"local":"execution-prestate","blockHash":"0x…","index":1}
{"stateRoot":"0x…","sender":{},"recipient":{},"beneficiary":{}}
```

Replace each empty object with a full account proof. The packet limit is
256 KiB. A block hash alone cannot identify this intermediate state.
Its derivation from the preceding block operations is unverified.

The checked profile is an ordinary positive type-2 transfer that consumes
21,000 gas. The engine receives the actual signed gas limit and checks
the charge after unused gas is returned.
The three accounts must be distinct and have empty code. Both user
addresses must be at least 65536 to exclude the low address range.
The engine uses its Cancun call rules on Sepolia chain ID 11155111.
This is a limited transfer simulation. It cannot certify the current
network fork. A successful report requires matching status, empty Cancun execution logs,
gas counters, price, fees and end-of-block user balances, nonces,
presence and code. Other activity affecting either user can make the
projection disagree. A refusal alone does not establish invalidity.
The EIP-7708 log is checked separately by the receipt reader.
The beneficiary's tip is calculated, but the end-of-block beneficiary
balance and full post-state root are not checked.

```sh
python3 ethereum-wallet/scripts/sepolia-capture.py --execute "$HASH" "$FROM" "$TO" "$WEI" first.jsonl second.jsonl
```

### Follow a transfer without retaining signed bytes

Use `--track` when you have the public transaction hash, expected sender,
recipient and amount. This mode has no signing or submission path. To
replay the simulated return from the wallet package, run

```sh
python3 scripts/sepolia-review.py --track \
  0x32464e15162a329c94a245177576d6157448caf01adc4e682e2eb05bb08e44c8 \
  0x7e5f4552091a69125d5dfcb7b8c2659029395bdf \
  0x9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f \
  9000000000000000 vectors/sepolia-track.jsonl
```

Use sepolia-capture.py with the same arguments for JSON. An optional
second file uses IDs starting at 101. The read-only adapter's `track`
mode records this sequence only after separate approval for live reads.

1. IDs 1–3 check the chain, raw transaction and receipt. Lean verifies
   signed bytes against the expected hash, parties and amount when
   available. It rejects inconsistent evidence.
2. With no receipt, ID 4 checks the transaction by hash. If all three
   lookups are null, the report says unknown and envelopeChecked is
   false. There is no verified nonce or sender. Missing bytes with a
   non-null transaction or receipt are refused.
3. With a receipt, IDs 4–6 check the finalized tag, numbered block and
   receipt again. Exit 0 requires matching successful RPC-finalized
   observations. This is a provider claim. It supplies no consensus
   proof, balance evidence or guarantee of source independence.

Unknown or unstable results cannot justify automatic resubmission.
For a suspected replacement and known public signed envelopes, use
the separate status mode below.

### Follow a transaction through recorded observations

Use a separate status recording to distinguish a missing transaction
from a pending one and check for changed receipts or a replacement.
From `formal/lean4` after building `sepolia-replay`, run

```sh
python3 ethereum-wallet/scripts/test-sepolia-status.py
python3 ethereum-wallet/scripts/sepolia-capture.py --status "$HASH" "$FROM" "$TO" "$WEI" first.jsonl second.jsonl
```

The second file is optional. Use the exact request lines emitted by the
binary with `--status` before any `--compare` flag. Supply the chain ID
reply (ID 1), then this local exchange, replacing the placeholders with
the expected hash and original signed public envelope.

```json
{"local":"status-envelopes","hash":"0x…"}
{"raw":"0x…","candidateRaw":null}
```

Only use already public test transactions. Never send a local packet to
an RPC endpoint. A candidate is optional. When available, replace null
with its signed envelope. The current profile admits only positive
simple type-2 transfers, excluding self-cancellations and contract calls.
A competing transfer needs a different hash with the same recovered
sender, Sepolia chain ID and nonce. The tool does not discover candidates.

* ID 2 asks for the original receipt. If missing, ID 3 checks the
  transaction by hash. A matching entry with null placement fields
  gives `pending`. Two missing results give `unknown`. Neither shows
  replacement. ID 4 checks the candidate receipt if one was supplied.
* For an included transaction, IDs 5–7 read the finalized tag, the block
  at the receipt height and the receipt again. The reader checks the
  numbered block hash, unique transaction position and stable receipt
  placement and status. For a replacement, ID 8 rechecks that the
  original still lacks a receipt. Changed observations give `unstable`.
  Retry with a fresh recording. A failed transaction can consume the
  nonce. Check `observedSuccess` independently of inclusion.
  On `replaced`, the original recipient and amount remain under
  `recipient` and `amountWei`. The reader takes `replacementRecipient`
  and `replacementAmountWei` from the competing signed transaction.
  Its receipt belongs to `observedHash`. Even a successful receipt
  here gives no evidence that the original recipient was paid.
* `rpc-finalized` means the provider reports a finalized height covering
  the inclusion block, with the same hash at equal height. The report
  names both heights and hashes. There is no ancestry or consensus proof.
  Differences in finalized tags also cause paired reports to disagree.
* Exit 0 requires a successful RPC-finalized original and agreement when
  comparing. Exit 2 covers all other valid observations including
  `replaced`. Exit 1 refuses inconsistent or malformed input. The status
  stream checks placement and status only. Use the main replay capture
  for fee, balance, proof and execution evidence.

### Prepare an unsigned return from an incoming recording

From `formal/lean4`, build `sepolia-replay` as above. This example reads
a local fixture, requires no key and emits a fee quote and EIP-1559 signing
hash. The signing hash identifies the unsigned payload. A transaction hash
exists only after signing.

```sh
python3 ethereum-wallet/scripts/sepolia-capture.py --linked --return \
  9000000000000000 1000000000 3000000000 \
  0x0cc7ff5716e3af61a50b83250287265ef9bb6a42c439590ad7bce8e2aab0f2b7 \
  0x9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f \
  0x7e5f4552091a69125d5dfcb7b8c2659029395bdf \
  10000000000000000 ethereum-wallet/vectors/sepolia-return.jsonl
python3 ethereum-wallet/scripts/test-sepolia-return.py
```

The first three arguments are the return value, priority fee cap and
total fee cap per gas in decimal wei. Next supply the independently
expected incoming hash, sender, recipient and amount, then one or two
capture files. The planner reverses the verified parties. There is no
separate return address field. Both endpoints must be outside the low
65536 addresses. The example permits a maximum debit up to the smaller
of the credit and the current balance, including 21,000 gas at the cap.

The first 19 exchanges match account-proof mode. An unsuccessful or
unreconciled incoming payment produces no plan. ID 20 checks the
incoming block by number against its recorded hash, parent, state root
and base fee. IDs 21 and 28 must agree on the latest block projection.
IDs 22–26 read both balances, the return sender's nonce and both
empty-code account proofs at the latest hash. ID 27 checks the pending
nonce against both the committed nonce and the nonce after the credit.
The incoming transaction must still occupy the recorded position in the
numbered block and in any latest reply for the same height. This checks
the supplied hash list. The list alone cannot prove inclusion.
A second recording adds 100 to each ID. Different quotes yield exit 2.

With `--linked --return`, Lean checks the incoming header pair and
recomputes the header hashes at IDs 20, 21 and 28. A successful report
includes `quoteHeaderHashesChecked`. Plain `--return` remains available
for older unsigned recordings. The native signing session always
requires the stricter checks, including on the refreshed quote at IDs
120, 121 and 128. It recomputes the latest header hash again at ID 131
before any dispatch. A malformed header or mismatch ends the attempt.

Foafnaut checks the same quote before showing the fixed demo transfer.
The recorded nonce and fee are historical observations. An unchanged
pending nonce does not establish an empty mempool. The reader cannot
prove head freshness, ancestry across a gap or canonicality. A live
session would need a fresh check before separate human approval.

### Disposable account boundary (development only)

`EthereumWallet/SepoliaSession.lean` defines a native Linux library
entry for a future operator-controlled host. Neither the CLI nor the
Foafnaut page invokes the interactive entry. The form and native
self-test use a separate offline entry with published vectors. To run it after building the screen,
use these commands from `formal/lean4`.

```sh
ethereum-wallet/.lake/build/bin/sepolia-screen --check-fixtures
python3 ethereum-wallet/scripts/test-sepolia-screen.py
```

The library separates creation, signing and submission approval.

1. Require terminal input and a separate creation decision before opening
   the Linux kernel random device. Request 32 bytes and pass them directly
   to the existing opaque HACL* key constructor. Reject short reads and
   device failures. At most four samples are allowed for invalid scalars.
2. Only the public address goes to the operator's input callback. Require
   that exact address as the credit recipient. Check the public signed
   transfer, receipt, balance changes, both account proofs and return
   quote through the same reader used by the offline planner.
3. Display the transfer, network, balance, maximum debit, block and signing
   hash in the trusted terminal. Signing requires a second explicit choice.
   Then recheck chain ID at request 119 and repeat quote requests 120–128.
   Sign only when the reviewed and refreshed quotes match exactly.
   A later block can trigger a new review as described below. There
   is only one signing attempt per session.
4. The session keeps the signed envelope inside the native path. Show
   the locally computed transaction hash and transfer details. Require
   separate terminal consent to broadcast. On refusal, make no more RPC
   requests. Otherwise check chain, pending nonce and latest header at
   IDs 129–131. A later head requires the full quote checks again
   before offering a new submission decision. Keep the signature fixed.
5. Only then hand one eth_sendRawTransaction message to the host at ID
   132. The host must use one pinned provider with retries, redirects
   and logging disabled. Anyone with the envelope can relay it. There
   is no network adapter for this operation in the demo or replay CLI.

Each stage allows at most three decisions. If the head advances, the old
approval expires. A new review requires the same exact transfer, nonce,
account balance and fee caps, valid account proofs and a base fee within
the cap. A direct successor must reference the prior block. The prompts
show the estimate, maximum debit, block height and hash. The typed answer
includes the action, network name, digest suffix and block height. The
suffix is a confirmation aid, not authentication. An unchanged quote must
still pass a fresh check after consent. A cancellation, failed check,
same-height fork, backward movement or exhausted review limit aborts.
The same read IDs are reused serially. The host must pair each response
with its own request and never cache these reads. A slow operator or
provider can still exhaust this window. Larger gaps do not prove ancestry.

A matching reply means **acknowledged**. It establishes neither inclusion
nor finality. After dispatch any exception, provider error, missing reply,
malformed result or different hash means **uncertain**. Retain only the
local hash and use read-only status checks against that hash and nonce.
Do not resubmit automatically. An unknown lookup cannot rule out later
inclusion. The checks cannot prevent a change between observation and
dispatch, a dishonest provider or retries inside a misconfigured host.

The terminal, OS, kernel device, host callbacks and native runtime must
be trusted. A TTY cannot establish a user's identity or prevent injected
input. There is no persistent keystore, import, export, or backup. Heap
copies, buffering, swap, crash dumps and secure erasure are unresolved.
A live host still needs process isolation, a lifecycle for cancellation
and exit, operator review and separate human approval for live actions.
Fixture checks never draw account entropy or create a wallet. The host
uses randomness for form tickets and the terminal uses it for challenges.

### Read-only provider adapter (development, tested offline)

Run `python3 scripts/test-sepolia-observe.py` from this package after
building sepolia-replay and installing the locked differential test
dependencies. The test replaces HTTPSConnection before use.
It sends no traffic. The page, signer and submission session have no
connection to this adapter.

`scripts/sepolia_observe.py` is a Linux CLI for a separately approved
observation of an existing public transfer. It requires an explicit
`--read-sepolia` flag, one or two distinct `--host` DNS names, a fresh
output directory, a mode and the same expected fields as the offline
reader. Use a trusted local parent directory. Only HTTPS on port 443
at the root path is supported, with system certificate and hostname
verification. No URLs, credentials, environment proxy, redirects,
compressed responses or automatic retries. Each provider learns the
client IP and public queries. Never put secrets in arguments.

| Mode | Expected inputs in order | Maximum requests per host |
|---|---|---|
| track | hash, sender, recipient, decimal wei | 6 |
| rpc | hash, sender, recipient, decimal wei | 15 |
| accounts | same, with account proofs required | 19 |
| return | return wei, tip cap, fee cap, then the four transfer fields | 28 |
| journey | inbound hash, Alice, Bob, inbound wei, return hash, return wei | 38 |

Lean generates each request and checks its response before advancing.
The host enforces a read-only method list, sequential IDs, per-method
size caps, a 10-second socket timeout and a 180-second overall alarm.
It requires single-line application/json replies. It removes trailing
CR/LF without parsing and reserialising replies. Providers must support
raw transaction lookup. Balance modes also need canonical block hash selectors. Unsupported
methods, large blocks, missing historical state and invalid replies can
prevent evidence collection. No fallback silently changes the question.

For single transfers the private output directory holds 1.jsonl and optionally 2.jsonl for
replay with sepolia-capture.py. Inspect untrusted provider content for
sensitive metadata before sharing. Exit 0 means the Lean checks passed,
2 preserves a negative observation or disagreement, and 1 indicates a
refusal or transport failure. Two DNS names do not establish independent
backends. A moving head can also change a return quote between reads.
Ordered proofs, intermediate execution state and local status packets
need additional inputs and remain offline. No live provider has been
tested or selected here.

#### Collect and review both directions

The `journey` mode is read-only. Use it only after separate approval
for live reads and after both hashes are known. Supply both users'
expected terms independently of the provider. It runs the compiled
reader with `--linked --journey`. On each host it collects Alice to Bob
first, then Bob to Alice. Each leg starts with its own Sepolia chain
check and uses IDs 1–19 on the first provider or 101–119 on the second.
The host checks each lookup against the corresponding public hash. Lean
checks both header hashes per leg, account proofs and the return budget.
This does not authenticate consensus or prove receipt inclusion.

With two hosts the files under the chosen directory are `1-in.jsonl`,
`1-out.jsonl`, `2-in.jsonl` and `2-out.jsonl`. A missing receipt, bad
proof or malformed header stops collection. Inspect the failing leg with
the single-transfer modes. Two individually valid but conflicting reports
are retained with exit 2. Do not use them as evidence of agreement.

For **offline** review from the wallet package, set `DIR` to that directory.
Use the same six public fields as during collection. Omit the final pair
of paths for a single host.

```bash
terms=("$IN_HASH" "$ALICE" "$BOB" "$IN_WEI" "$OUT_HASH" "$OUT_WEI")
records=("$DIR/1-in.jsonl" "$DIR/1-out.jsonl" "$DIR/2-in.jsonl" "$DIR/2-out.jsonl")
node scripts/differential/sepolia-journey.mjs "${terms[@]}" "${records[@]}"
python3 scripts/sepolia-review.py --linked --journey "${terms[@]}" "${records[@]}"
```

The independent checker rejects disagreements. The local viewer shows
both reports for diagnosis. Do not change IDs or combine files across
collection runs.

### Brave Wallet cross-check

From `formal/lean4` with the pinned toolchain, build and run the offline
smoke test. The third command uses the existing differential test install
of EthereumJS 10.1.3 as an independent oracle. No keys or network needed.

```sh
lake -d ethereum-wallet build EthereumWallet sepolia-smoke
ethereum-wallet/.lake/build/bin/sepolia-smoke
node ethereum-wallet/scripts/differential/brave-type2.mjs
```

The ten rows in [brave-type2.txt](vectors/brave-type2.txt) are public
known answers from [Brave's GetSignedTransactionAndHash](https://github.com/brave/brave-core/blob/a173236a60802651b331c15223f02393f77618e2/components/brave_wallet/browser/eip1559_transaction_unittest.cc#L43-L134)
(Copyright © 2021 The Brave Authors, [MPL 2.0](https://mozilla.org/MPL/2.0/)).
Columns are decimal nonce, value, gas limit, priority cap, fee cap, then
lowercase hex envelope and transaction hash without prefixes. All use
chain ID 4 and destination 0x000000000000000000000000000000000000aaaa.
No key or Brave implementation code is included.

The library build checks fields, signing payload, byte-for-byte encoding,
hash and Sepolia refusal. The native smoke test also recovers every sender.
These vectors exercise historical type-2 codec compatibility. They supply
no evidence about a running Brave installation or a live transfer.

Brave [can request an estimate](https://github.com/brave/brave-core/blob/7f787fb072e48b9d49afea29a657e411b96e5d10/components/brave_wallet/browser/eth_tx_manager.cc#L455-L466).
The offline regression in `scripts/test-sepolia-linked.py` checks a
synthetic incoming payment whose signed limit is 30,000. The locked
EthereumJS test oracle signs with the existing public example key and
rebuilds the transaction trie leaf. The test rebuilds the linked headers,
executes both legs and checks the actual charge, maximum funding threshold
and combined fees. It does not predict the limit Brave will choose.
The Lean theorem `approved_gas` covers the operator's fixed signing limit.

### Review both directions together

Use `--journey` with one account-proof recording in each direction.
To compare two sources, append the second source's incoming and outgoing
recordings in that order. Each direction starts at ID 1 for source one
and 101 for source two. Use sepolia-capture.py for JSON or sepolia-review.py
for a local read-only Foafnaut page. Expected hashes, addresses and
amounts must come from outside the recordings.

From the wallet package, after building sepolia-replay, this offline
example takes the 19 account exchanges from each embedded fixture.

```sh
python3 scripts/test-sepolia-journey.py
work=$(mktemp -d)
head -n 38 vectors/sepolia-first.jsonl > "$work/in.jsonl"
head -n 38 vectors/sepolia-second.jsonl > "$work/out.jsonl"
python3 scripts/sepolia-review.py --linked \
  --reviewed 0x14390644d016a1fb5c87e7745b8fbb3f44ddb48c5cfa7ffedec6acbae21c51fd \
  --journey \
  0x0cc7ff5716e3af61a50b83250287265ef9bb6a42c439590ad7bce8e2aab0f2b7 \
  0x9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f \
  0x7e5f4552091a69125d5dfcb7b8c2659029395bdf 10000000000000000 \
  0x32464e15162a329c94a245177576d6157448caf01adc4e682e2eb05bb08e44c8 \
  9000000000000000 "$work/in.jsonl" "$work/out.jsonl"
```

The optional `--reviewed HASH` immediately before `--journey` takes
the **return signing hash** recorded independently during review.
Use the 32-byte hex digest from the terminal or the unsigned preview
(`plan.signingHash`). Keep the signed transaction hash in its usual
position as well. They identify different data. In this example the
unsigned digest starts with 0x1439 and the signed return with 0x3246.

Lean recomputes the signing hash from the checked return in each pair.
A mismatch refuses the report. Only an explicit successful comparison
adds `returnSigningHashMatched`. The digest covers the unsigned type-2
payload including the nonce, recipient, amount and both fee caps.
The sender is checked separately by recovery. A match cannot establish
who authorised a payment, the quote block or freshness. Taking the
expected digest from the completed transfer would defeat the check.

Lean requires successful receipts, isolated balance deltas and account
proofs for both legs. The return reverses the accounts, uses Bob's
post-credit nonce and costs at most the original credit even at the fee
cap. For adjacent transfers Lean checks the shared block hash, parent
hash, base fee, transaction position, state root, balances and nonces.
With one intervening block it checks the available parent link.

A longer interval is allowed. The report separates each participant's
net balance change across the gap from the two fees, and reports Alice's
nonce change. Net zero does not exclude offsetting activity. No ancestry,
source independence, wallet identity or finality follows from matching
observations. The default uses RPC for receipt and inclusion and
supplied state roots for account proofs. If either leg fails or contains
unrelated balance changes, inspect it separately.

For stronger evidence use the same mode on every leg. Put `--proofs`,
`--header-proofs` or `--execute` immediately after `--journey` and
supply the complete corresponding files. To check both RPC headers on
every leg as well, use the following argument order with four previously
assembled raw block captures.

```sh
python3 scripts/sepolia-review.py --linked --journey --header-proofs \
  "$IN_HASH" "$ALICE" "$BOB" "$IN_WEI" "$OUT_HASH" "$OUT_WEI" \
  in1.jsonl out1.jsonl in2.jsonl out2.jsonl
```

The parent link check covers each transfer separately. Gaps between
legs still need independent ancestry evidence. Check status separately.

### Offline Linux regression gate

On a clean tracked checkout, start in `formal/lean4`. Install the locked
test oracle once. The gate itself needs the pinned Lean toolchain, Node
22 or later, Python 3, GCC and Linux x86-64. It uses local fixtures and
loopback HTTP only. No provider, operator key or live wallet is required.

```sh
npm ci --prefix ethereum-wallet/scripts/differential --ignore-scripts --no-audit --no-fund
EXPECTED_HEAD=$(git rev-parse HEAD) bash ethereum-wallet/scripts/check-sepolia.sh
```

When testing a specific revision, set EXPECTED_HEAD to its full commit
ID independently. The script refuses a mismatch and checks tracked
changes before and after the run. For release evidence use a fresh
checkout. The script cannot exclude stale or untracked local inputs.

Results go under `ethereum-wallet/.lake/sepolia-evidence/<commit>/`.
Use the PASS file only for a completed run. Check versions.txt,
SHA256SUMS, gate.log, build.log and the JSON audit reports. The smoke
tests use published examples. The observer tests replace HTTPS with an
in-memory peer. The screen tests exercise the compiled process and HTTP
forms. A passing gate does not establish a native browser run, the
availability of any public chain or a successful live transfer.

### Cross-check the recorded round trip with EthereumJS

This is an independent **test oracle**. The wallet, reader and HTTP hosts
never import it. Use Node 22 or later with the existing locked differential
dependencies and a compiled sepolia-replay. From the wallet package, run

```sh
node scripts/differential/sepolia-journey.mjs --self-test
```

For operator-selected account recordings give the same arguments that
follow `--journey`. Supply both hashes, addresses and decimal wei amounts
independently of the captures. One pair suffices for local testing. Use
two independent sources for the interoperability demonstration.

```sh
node scripts/differential/sepolia-journey.mjs --reviewed "$RETURN_SIGNING_HASH" \
  "$IN_HASH" "$ALICE" "$BOB" "$IN_WEI" "$OUT_HASH" "$OUT_WEI" \
  incoming/1.jsonl outgoing/1.jsonl incoming/2.jsonl outgoing/2.jsonl
```

The harness reads each account recording once. It feeds the original
response bytes to the compiled Lean reader, compares every request and
requires agreement when two sources are supplied. EthereumJS 10.1.3
decodes and reserializes both transactions, recovers their senders,
computes both signing and transaction hashes, intrinsic gas, effective
tips and costs. Omit the optional `--reviewed` argument and its value
if no independent return preview exists.
Separate integer checks compare receipt placement and success, gas, fees,
nonces, before and after balances, return budget and intervening changes.
A mismatch exits nonzero without publishing a report.

The JSON result contains the matched Lean report and SHA-256 digests of
the exact input files in argument order. It omits signed envelopes. CI
stores the synthetic run in journey-oracle.json. The second pair in the
self-test repeats the fixtures with different request IDs. It supplies
no independent observation of the network. EthereumJS checks the signed
transactions. Only Lean verifies the account proof paths here. Neither
implementation authenticates the canonical head or independently executes
the containing blocks in this comparison. Receipt fields come from RPC.
