// Offline test oracle only. Neither the wallet nor its hosts import this file.
// Arguments are the six expected --journey fields followed by one or two
// pairs of account captures. Optional prefix --reviewed RETURN_SIGNING_HASH.
// No network, signing, secrets or file output.
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { closeSync, fstatSync, openSync, readFileSync, readSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { Common, Hardfork, Sepolia } from '@ethereumjs/common'
import { createTxFromRLP } from '@ethereumjs/tx'
import { bytesToHex, hexToBytes } from '@ethereumjs/util'

const common = new Common({ chain: Sepolia, hardfork: Hardfork.Prague })
const binary = fileURLToPath(new URL('../../.lake/build/bin/sepolia-replay', import.meta.url))
const sha = bytes => createHash('sha256').update(bytes).digest('hex')
const equal = assert.deepStrictEqual
function quantity(s) {
  assert(typeof s === 'string' && /^0x(0|[1-9a-fA-F][0-9a-fA-F]{0,63})$/.test(s))
  return BigInt(s)
}
function integer(s) {
  const n = Number(quantity(s))
  assert(Number.isSafeInteger(n))
  return n
}
function data(s, width) {
  assert(typeof s === 'string' && s.length === 2 + 2 * width && /^0x[0-9a-fA-F]+$/.test(s))
  return s.toLowerCase()
}

// Bound the read and use this single copy for both implementations.
function capture(path) {
  const fd = openSync(path, 'r')
  try {
    const stat = fstatSync(fd)
    assert(stat.isFile() && stat.size > 0 && stat.size <= 2 ** 21)
    const bytes = Buffer.alloc(stat.size)
    equal(readSync(fd, bytes), bytes.length)
    equal(readSync(fd, Buffer.alloc(1)), 0)
    return bytes
  } finally {
    closeSync(fd)
  }
}

function split(bytes) {
  const lines = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(bytes).split('\n')
  equal(lines.pop(), '')
  equal(lines.length, 38)
  return Array.from({ length: 19 }, (_, i) => {
    const request = lines[i * 2], reply = Buffer.from(lines[i * 2 + 1])
    assert(Buffer.byteLength(request) < 1024 && reply.length > 0 && reply.length <= 262144)
    return { request, reply }
  })
}

function lean(fields, sources, reviewed) {
  const expected = [], frames = []
  for (const [i, leg] of sources.entries()) {
    if (i > 0) expected.push(i === 2 ? '{"capture":2}' : '{"direction":2}')
    for (const { request, reply } of leg) {
      expected.push(request)
      const size = Buffer.alloc(4)
      size.writeUInt32BE(reply.length)
      frames.push(size, reply)
    }
  }
  const mode = sources.length === 4 ? ['--journey', '--compare'] : ['--journey']
  if (reviewed !== undefined) mode.unshift('--reviewed', reviewed)
  const p = spawnSync(binary, [...mode, ...fields], { input: Buffer.concat(frames), timeout: 40000 })
  equal(p.status, 0)
  const lines = p.stdout.toString('utf8').split('\n')
  equal(lines.pop(), '')
  const report = JSON.parse(lines.pop())
  equal(lines, expected)
  if (sources.length === 2) return report
  equal(report.agree, true)
  equal(report.first, report.second)
  return report.first
}

function inspect(rows, offset, expectedHash, from, to, value) {
  function rpc(i, name, params) {
    const { request, reply } = rows[i - 1]
    const id = offset + i
    equal(JSON.parse(request), { jsonrpc: '2.0', id, method: 'eth_' + name, params })
    const r = JSON.parse(reply)
    equal([r.id, r.jsonrpc, 'error' in r], [id, '2.0', false])
    return r.result
  }
  equal(quantity(rpc(1, 'chainId', [])), 11155111n)
  const raw = rpc(2, 'getRawTransactionByHash', [expectedHash])
  const tx = createTxFromRLP(hexToBytes(raw), { common })
  equal(tx.type, 2)
  equal(tx.chainId, 11155111n)
  equal(tx.data.length, 0)
  equal(tx.accessList.length, 0)
  const used = tx.getIntrinsicGas()
  equal(used, 21000n)
  assert(tx.gasLimit >= used)
  equal(bytesToHex(tx.serialize()), raw.toLowerCase())
  const hash = bytesToHex(tx.hash()), sender = tx.getSenderAddress().toString(), recipient = tx.to.toString()
  equal([hash, sender, recipient, tx.value], [expectedHash, from, to, BigInt(value)])
  const receipt = rpc(3, 'getTransactionReceipt', [hash])
  equal([data(receipt.transactionHash, 32), data(receipt.from, 20), data(receipt.to, 20)],
    [hash, sender, recipient])
  equal([integer(receipt.type), integer(receipt.status)], [2, 1])
  const childHash = data(receipt.blockHash, 32)
  const child = rpc(4, 'getBlockByHash', [childHash, false])
  if (tx.gasLimit > used) assert(tx.gasLimit <= quantity(child.gasLimit))
  const parentHash = data(child.parentHash, 32)
  const prev = rpc(5, 'getBlockByHash', [parentHash, false])
  equal(data(child.hash, 32), childHash)
  equal(data(prev.hash, 32), parentHash)
  equal(integer(child.number), integer(receipt.blockNumber))
  equal(integer(prev.number) + 1, integer(child.number))
  const index = integer(receipt.transactionIndex)
  equal(data(child.transactions[index], 32), hash)
  const base = quantity(child.baseFeePerGas)
  const price = base + tx.getEffectivePriorityFee(base)
  equal(quantity(receipt.effectiveGasPrice), price)
  equal(quantity(receipt.gasUsed), used)
  const fee = used * price
  equal(tx.getUpfrontCost(base), tx.value + fee + (tx.gasLimit - used) * price)

  function pin(header, start, proof) {
    const selector = { blockHash: data(header.hash, 32), requireCanonical: true }
    const balances = [sender, recipient].map((address, j) => {
      const balance = quantity(rpc(start + j, 'getBalance', [address, selector]))
      equal(rpc(start + j + 3, 'getCode', [address, selector]), '0x')
      const account = rpc(proof + j, 'getProof', [address, [], selector])
      equal(data(account.address, 20), address)
      equal(quantity(account.balance), balance)
      return { balance, nonce: quantity(account.nonce) }
    })
    equal(quantity(rpc(start + 2, 'getTransactionCount', [sender, selector])), balances[0].nonce)
    return { height: integer(header.number), hash: selector.blockHash, stateRoot: data(header.stateRoot, 32),
      senderWei: String(balances[0].balance), recipientWei: String(balances[1].balance),
      senderNonce: String(balances[0].nonce), recipientNonce: String(balances[1].nonce) }
  }
  const parent = pin(prev, 6, 16), block = pin(child, 11, 18)
  equal(BigInt(parent.senderNonce), tx.nonce)
  equal(BigInt(block.senderNonce), tx.nonce + 1n)
  equal(BigInt(parent.senderWei) - BigInt(block.senderWei), tx.value + fee)
  equal(BigInt(block.recipientWei) - BigInt(parent.recipientWei), tx.value)
  assert(BigInt(parent.senderWei) >= tx.value + tx.gasLimit * tx.maxFeePerGas)
  return { hash, sender, recipient, amountWei: String(tx.value), nonce: String(tx.nonce),
    signingHash: bytesToHex(tx.getHashedMessageToSign()),
    chainId: 11155111, index, success: true, gasLimit: String(tx.gasLimit), gasUsed: Number(used),
    senderResidualWei: String(BigInt(block.senderWei) - BigInt(parent.senderWei) + tx.value + fee),
    recipientResidualWei: String(BigInt(block.recipientWei) - BigInt(parent.recipientWei) - tx.value),
    nonceMatches: true, parentCoversMaxDebit: true, balancesAgree: true,
    effectiveGasPriceWei: String(price), feeWei: String(fee), baseFeeWei: String(base),
    tipCapWei: String(tx.maxPriorityFeePerGas), feeCapWei: String(tx.maxFeePerGas), parent, block }
}

function compareLeg(oracle, checked) {
  const { parent, block, ...fields } = oracle
  for (const key of Object.keys(fields)) equal(checked[key], fields[key])
  for (const name of ['parent', 'block']) {
    const { stateRoot, recipientNonce, ...snapshot } = oracle[name]
    equal(checked[name], snapshot)
    equal(checked.accountEvidence[name].stateRoot, stateRoot)
    equal(checked.accountEvidence[name].recipientNonce, recipientNonce)
  }
}

function verify(fields, buffers, reviewed) {
  const sources = buffers.map(split)
  const report = lean(fields, sources, reviewed)
  equal(report.returnSigningHashMatched, reviewed === undefined ? undefined : true)
  const [inHash, alice, bob, inWei, outHash, outWei] = fields.map(s => s.toLowerCase())
  for (let i = 0; i < sources.length; i += 2) {
    const offset = i === 0 ? 0 : 100
    const a = inspect(sources[i], offset, inHash, alice, bob, inWei)
    const b = inspect(sources[i + 1], offset, outHash, bob, alice, outWei)
    if (reviewed !== undefined) equal(b.signingHash, data(reviewed, 32))
    compareLeg(a, report.received)
    compareLeg(b, report.returned)
    equal(a.block.recipientNonce, b.nonce)
    equal(b.gasLimit, '21000')
    assert(BigInt(b.amountWei) + BigInt(b.gasLimit) * BigInt(b.feeCapWei) <= BigInt(a.amountWei))
    equal(report.interveningBlocks, b.parent.height - a.block.height)
    equal(BigInt(report.aliceGapWei), BigInt(b.parent.recipientWei) - BigInt(a.block.senderWei))
    equal(BigInt(report.bobGapWei), BigInt(b.parent.senderWei) - BigInt(a.block.recipientWei))
    equal(BigInt(report.aliceGapNonce), BigInt(b.parent.recipientNonce) - BigInt(a.block.senderNonce))
    equal(BigInt(report.totalFeeWei), BigInt(a.feeWei) + BigInt(b.feeWei))
  }
  return { matched: true, oracle: 'EthereumJS', captureSHA256: buffers.map(sha), report }
}
function selfTest() {
  const fields = [
    '0x0cc7ff5716e3af61a50b83250287265ef9bb6a42c439590ad7bce8e2aab0f2b7',
    '0x9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f',
    '0x7e5f4552091a69125d5dfcb7b8c2659029395bdf', '10000000000000000',
    '0x32464e15162a329c94a245177576d6157448caf01adc4e682e2eb05bb08e44c8', '9000000000000000',
  ]
  const pair = ['first', 'second'].map(name => {
    const fixture = new URL('../../vectors/sepolia-' + name + '.jsonl', import.meta.url)
    return Buffer.from(readFileSync(fixture, 'utf8').split('\n').slice(0, 38).join('\n') + '\n')
  })
  const copy = pair.map(bytes => Buffer.from(bytes.toString().replace(/"id":(\d+),/g,
    (_, n) => '"id":' + (Number(n) + 100) + ',')))
  const digest = '0x14390644d016a1fb5c87e7745b8fbb3f44ddb48c5cfa7ffedec6acbae21c51fd'
  const result = verify(fields, [...pair, ...copy], digest)
  equal(result.report.returned.signingHash, digest)
  assert.throws(() => verify(fields, pair, fields[4]))
  equal(result.report.totalFeeWei, '105000000000000')
  const rows = split(pair[0])
  const original = inspect(rows, 0, ...fields.slice(0, 4))
  // Exercise the comparator independently of Lean's refusal paths.
  for (const key of ['hash', 'signingHash', 'sender', 'recipient', 'amountWei', 'nonce', 'success',
    'gasUsed', 'gasLimit', 'effectiveGasPriceWei', 'feeWei', 'index', 'senderResidualWei',
    'recipientResidualWei', 'nonceMatches', 'parentCoversMaxDebit', 'balancesAgree']) {
    assert.throws(() => compareLeg(original, { ...result.report.received, [key]: null }))
  }
  for (const name of ['parent', 'block']) {
    const changed = structuredClone(result.report.received)
    changed[name].recipientWei = '1'
    assert.throws(() => compareLeg(original, changed))
  }
  // Change only the RPC data supplied to the independent implementation.
  for (const [id, edit] of [
    [3, r => { r.result.effectiveGasPrice = '0x1' }],
    [3, r => { r.result.status = '0x0' }],
    [8, r => { r.result = '0x9' }],
    [12, r => { r.result = '0x1' }],
  ]) {
    const changed = rows.slice()
    const r = JSON.parse(rows[id - 1].reply)
    edit(r)
    changed[id - 1] = { ...rows[id - 1], reply: Buffer.from(JSON.stringify(r)) }
    assert.throws(() => inspect(changed, 0, ...fields.slice(0, 4)))
  }
  assert.throws(() => verify(fields, [...pair, ...pair]))
  return { ...result, synthetic: true, controls: 25 }
}

try {
  const args = process.argv.slice(2)
  if (args.length === 1 && args[0] === '--self-test') {
    console.log(JSON.stringify(selfTest()))
  } else {
    let reviewed
    if (args[0] === '--reviewed') {
      reviewed = data(args[1], 32)
      args.splice(0, 2)
    }
    assert(args.length === 8 || args.length === 10)
    console.log(JSON.stringify(verify(args.slice(0, 6), args.slice(6).map(capture), reviewed)))
  }
} catch {
  console.error('Sepolia comparison refused. Check expected fields, recordings and Lean reader.')
  process.exitCode = 1
}
