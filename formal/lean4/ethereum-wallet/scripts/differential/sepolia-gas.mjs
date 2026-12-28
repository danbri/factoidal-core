// Test-only synthetic first transaction using the published EIP-155 example.
// No external arguments, funds, or provider. Never fund the example accounts.
import { Common, Hardfork, Sepolia } from '@ethereumjs/common'
import { createFeeMarket1559Tx } from '@ethereumjs/tx'
import { bytesToHex } from '@ethereumjs/util'
import { RLP } from '@ethereumjs/rlp'
import { keccak_256 } from '@noble/hashes/sha3.js'

const common = new Common({ chain: Sepolia, hardfork: Hardfork.Prague })
const tx = createFeeMarket1559Tx({
  chainId: 11155111n, nonce: 7n, value: 10000000000000000n,
  to: '0x7e5f4552091a69125d5dfcb7b8c2659029395bdf',
  gasLimit: 30000n, maxFeePerGas: 3000000000n, maxPriorityFeePerGas: 1000000000n,
}, { common }).sign(new Uint8Array(32).fill(0x46))
// Single-leaf transaction trie, compact path for RLP(0).
const leaf = RLP.encode([Uint8Array.of(0x20, 0x80), tx.serialize()])
console.log(JSON.stringify({ raw: bytesToHex(tx.serialize()), hash: bytesToHex(tx.hash()),
  transactionsRoot: bytesToHex(keccak_256(leaf)), transactionProof: [bytesToHex(leaf)] }))
