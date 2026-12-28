// Offline test oracle only. Reuse the cleanroom's pinned EthereumJS install.
import { MerklePatriciaTrie, createMerkleProof, RLP, bytes, hex, nat,
  emptyRoot, emptyCode, checkSources } from '../../evm-cleanroom/scripts/witness/oracle.mjs'
checkSources()
const alice = '0x9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f'
const bob = '0x7e5f4552091a69125d5dfcb7b8c2659029395bdf'
const data = b => '0x' + hex(b)
const quantity = n => '0x' + n.toString(16)
const miner = '0x' + 'ab'.repeat(20)
const tip = 21_000_000_000_000n
const fixtures = {}
for (const [height, a, b, tips] of [
  [15, [7, 20_000_000_000_000_000n], null, 0],
  [16, [8, 9_947_500_000_000_000n], [0, 10_000_000_000_000_000n], 1],
  [17, [8, 18_947_500_000_000_000n], [1, 947_500_000_000_000n], 3],
  ['pre', [8, 9_947_500_000_000_000n], [0, 10_000_000_000_000_000n], 2],
  ['nonce', [8, 9_947_500_000_000_000n], [1, 10_000_000_000_000_000n], 2],
  ['poor', [8, 9_947_500_000_000_000n], [0, 9_052_500_000_000_000n], 2],
  ['extra', [8, 9_947_500_000_000_001n], [0, 10_000_000_000_000_000n], 2]
]) {
  const trie = new MerklePatriciaTrie({ useKeyHashing: true })
  const accounts = [[alice, a], [bob, b], [miner, tips ? [0, tip * BigInt(tips)] : null]]
  for (const [address, pair] of accounts) {
    if (pair) await trie.put(bytes(address), RLP.encode([
      nat(pair[0]), nat(pair[1]), bytes(emptyRoot), bytes(emptyCode)]))
  }
  const block = { stateRoot: data(trie.root()) }
  for (const [address, pair] of accounts) {
    const [nonce, balance] = pair ?? [0, 0n]
    block[address] = { address, balance: quantity(balance), nonce: quantity(nonce),
      codeHash: '0x' + emptyCode, storageHash: '0x' + emptyRoot, storageProof: [],
      accountProof: (await createMerkleProof(trie, bytes(address))).map(data) }
  }
  fixtures[height] = block
}
console.log(JSON.stringify(fixtures, null, 2))
