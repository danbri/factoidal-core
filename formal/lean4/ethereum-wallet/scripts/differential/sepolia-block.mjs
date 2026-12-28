// Synthetic offline block wrapper for the ordered trie oracle. Test only.
// Filler transactions exercise RLP boundaries. This is not chain history.
import { readFileSync } from 'node:fs'
import { RLP } from '@ethereumjs/rlp'
import { keccak_256 } from '@noble/hashes/sha3.js'
import { bytesToHex, hexToBytes } from '@ethereumjs/util'

const { block: b, transactions, prague } = JSON.parse(readFileSync(0, 'utf8'))
const hash = bytes => bytesToHex(keccak_256(bytes))
const h = [b.parentHash, hash(RLP.encode([])), b.miner, b.stateRoot, b.transactionsRoot,
  b.receiptsRoot, b.logsBloom, 0n, BigInt(b.number), BigInt(b.gasLimit), BigInt(b.gasUsed),
  BigInt(b.timestamp), b.extraData ?? '0x', b.mixHash, '0x0000000000000000', BigInt(b.baseFeePerGas),
  '0x' + '11'.repeat(32), 0n, 0n, '0x' + '22'.repeat(32)]
const extended = b.slotNumber !== undefined
if (prague || extended) h.push('0x' + '33'.repeat(32))
if (extended) h.push(b.blockAccessListHash, BigInt(b.slotNumber))
const values = transactions.map(hexToBytes)
const body = values.map(v => v[0] >= 192 ? RLP.decode(v) : v)
const raw = bytesToHex(RLP.encode([h, body, [], []]))
console.log(JSON.stringify({ raw, header: bytesToHex(RLP.encode(h)), hash: hash(RLP.encode(h)),
  hashes: values.map(hash), fields: {
    sha3Uncles: h[1], difficulty: '0x0', extraData: h[12], nonce: h[14],
    withdrawalsRoot: h[16], blobGasUsed: '0x0', excessBlobGas: '0x0', parentBeaconBlockRoot: h[19],
    ...(prague || extended ? { requestsHash: h[20] } : {})
  } }))
