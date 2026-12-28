// Offline EIP-7708 oracle for the two fixed simple payments. Build the
// receipt trie explicitly for keys RLP(0) and optionally RLP(1).
import { RLP } from '@ethereumjs/rlp'
import { keccak_256 as digest } from '@noble/hashes/sha3.js'
import { bytesToHex, hexToBytes } from '@ethereumjs/util'
import { readFileSync } from 'node:fs'
import assert from 'node:assert/strict'

const r = JSON.parse(readFileSync(0, 'utf8'))
const index = Number(BigInt(r.transactionIndex))
assert(index === 0 || index === 1)
const word = x => '0x' + BigInt(x).toString(16).padStart(64, '0')
const address = '0x' + 'ff'.repeat(19) + 'fe'
const signature = new TextEncoder().encode('Transfer(address,address,uint256)')
const topics = [bytesToHex(digest(signature)), word(r.from), word(r.to)]
const data = word(index ? 9000000000000000n : 10000000000000000n)
const bloom = new Uint8Array(256)
for (const item of [address, ...topics]) {
  const h = digest(hexToBytes(item))
  for (const i of [0, 2, 4]) {
    const bit = (h[i] * 256 + h[i+1]) & 2047
    bloom[255 - (bit >> 3)] |= 1 << (bit & 7)
  }
}
const raw = Uint8Array.of(2, ...RLP.encode([1, BigInt(r.cumulativeGasUsed), bloom, [[address, topics, data]]]))
let receiptProof, previousProof = []
if (index === 0) {
  receiptProof = [RLP.encode(['0x2080', raw])]
} else {
  const prior = RLP.encode([1, 21000, new Uint8Array(256), []])
  const left = RLP.encode(['0x31', raw])
  const right = RLP.encode(['0x30', prior])
  const branch = Array(17).fill('0x')
  branch[0] = digest(left)
  branch[8] = digest(right)
  const root = RLP.encode(branch)
  receiptProof = [root, left]
  previousProof = [root, right]
}
console.log(JSON.stringify({ logs: [{ address, topics, data, removed: false }],
  logsBloom: bytesToHex(bloom), receiptsRoot: bytesToHex(digest(receiptProof[0])),
  receiptProof: receiptProof.map(x => bytesToHex(x)), previousProof: previousProof.map(x => bytesToHex(x)) }))
