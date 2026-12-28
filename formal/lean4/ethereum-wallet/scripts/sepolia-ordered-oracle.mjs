// Test-only oracle. No network. Inputs are ordered raw trie values, including
// any typed prefix. Never import the oracle into the wallet.
import { readFileSync } from 'node:fs'
import assert from 'node:assert/strict'
import { MerklePatriciaTrie, createMerkleProof, RLP, bytes, hex, nat, checkSources }
  from '../../evm-cleanroom/scripts/witness/oracle.mjs'

checkSources()
const data = b => '0x' + hex(b)
const key = i => RLP.encode(nat(i))
const proof = async (tree, i) => (await createMerkleProof(tree, key(i))).map(data)

async function build({ transactions, receipts, index }) {
  assert(Array.isArray(transactions) && Array.isArray(receipts))
  assert(transactions.length === receipts.length)
  assert(Number.isSafeInteger(index) && index >= 0 && index < transactions.length)
  const tx = new MerklePatriciaTrie({ useKeyHashing: false })
  const rc = new MerklePatriciaTrie({ useKeyHashing: false })
  for (let i = 0; i < transactions.length; ++i) {
    const raw = bytes(transactions[i]), receipt = bytes(receipts[i])
    assert(raw.length && receipt.length)
    await tx.put(key(i), raw)
    await rc.put(key(i), receipt)
  }
  return {
    roots: { transactionsRoot: data(tx.root()), receiptsRoot: data(rc.root()) },
    packet: {
      transactionProof: await proof(tx, index),
      receiptProof: await proof(rc, index),
      previousProof: index ? await proof(rc, index - 1) : []
    }
  }
}

function receipt(cumulative, type = 2) {
  const payload = RLP.encode([nat(1), nat(cumulative), new Uint8Array(256), []])
  return data(type ? Uint8Array.of(type, ...payload) : payload)
}

async function fixtures() {
  const lean = readFileSync(new URL('../EthereumWallet/RoundTripTests.lean', import.meta.url), 'utf8')
  const raw = [...lean.matchAll(/def raw(?:In|Out) := "([0-9a-f]+)"/g)].map(m => '0x' + m[1])
  assert.equal(raw.length, 2)
  const out = {}
  for (const [name, index, current, previous, type] of [
    ['first', 0, 0, 0, 0], ['second', 1, 1, 21000, 0],
    ['wide', 128, 0, 128 * 21000, 3], ['wrongDelta', 1, 1, 21001, 2],
    ['unknownType', 1, 1, 21000, 127], ['middle', 256, 0, 256 * 21000, 3],
    ['large', 1, 1, 21000, 0]
  ]) {
    // Synthetic filler only exercises trie shape. This is not a valid block.
    const transactions = Array.from({ length: index }, (_, i) => data(RLP.encode([nat(i)])))
    if (name === 'large') transactions[0] = data(RLP.encode([new Uint8Array(8192)]))
    const receipts = transactions.map((_, i) => receipt((i + 1) * 21000))
    if (index) receipts[index - 1] = receipt(previous, type)
    transactions.push(raw[current])
    receipts.push(receipt((index + 1) * 21000))
    if (name === 'middle') {
      for (let i = index + 1; i < 274; ++i) {
        transactions.push(data(RLP.encode([nat(i)])))
        receipts.push(receipt((i + 1) * 21000))
      }
    }
    out[name] = await build({ transactions, receipts, index })
  }
  return out
}

if (process.argv.length === 2) {
  console.log(JSON.stringify(await fixtures(), null, 2))
} else {
  assert.equal(process.argv.length, 3)
  const input = JSON.parse(readFileSync(process.argv[2], 'utf8'))
  const { roots, packet } = await build(input)
  assert.deepEqual(roots, input.roots, 'compare against both supplied header roots')
  console.log(JSON.stringify(packet))
}
