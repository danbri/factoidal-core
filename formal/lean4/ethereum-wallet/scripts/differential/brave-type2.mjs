// Offline test oracle only. Public chain-4 envelopes, no keys or signing.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { createCustomCommon, Hardfork, Mainnet } from '@ethereumjs/common'
import { createTxFromRLP } from '@ethereumjs/tx'
import { bytesToHex, hexToBytes } from '@ethereumjs/util'

const common = createCustomCommon({ chainId: 4 }, Mainnet, { hardfork: Hardfork.London })
const rows = readFileSync(new URL('../../vectors/brave-type2.txt', import.meta.url), 'utf8').trim().split('\n')
assert.equal(rows.length, 10)
assert.equal(new Set(rows).size, 10)
for (const line of rows) {
  const fields = line.split(' ')
  assert.equal(fields.length, 7)
  const [, , , , , raw, hash] = fields
  const tx = createTxFromRLP(hexToBytes('0x' + raw), { common })
  assert.equal(tx.type, 2)
  assert.equal(tx.chainId, 4n)
  assert.deepEqual([tx.nonce, tx.value, tx.gasLimit, tx.maxPriorityFeePerGas, tx.maxFeePerGas],
    fields.slice(0, 5).map(BigInt))
  assert.equal(tx.to.toString(), '0x000000000000000000000000000000000000aaaa')
  assert.equal(tx.data.length, 0)
  assert.equal(tx.accessList.length, 0)
  assert.equal(bytesToHex(tx.serialize()), '0x' + raw)
  assert.equal(bytesToHex(tx.hash()), '0x' + hash)
  assert.equal(tx.getSenderAddress().toString(), '0xfe3b557e8fb62b89f4916b721be55ceb828dbd73')
}
console.log('PASS: 10 historical Brave Wallet envelopes checked with EthereumJS')
