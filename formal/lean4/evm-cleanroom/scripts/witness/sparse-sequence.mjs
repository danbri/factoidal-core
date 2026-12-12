#!/usr/bin/env node
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { MerklePatriciaTrie, bytes, hex, proofRequest, checkSources, digest, keccak } from './oracle.mjs'
checkSources()
const bin=fileURLToPath(new URL('../../.lake/build/bin/evm-sparse-sequence-probe',import.meta.url))
const opt='--dangerously-enable-unverified-keccak'
function call(root,bag,writes,flag=opt,code=0){
  const p=spawnSync(bin,[flag,root,String(bag.length),...bag,...writes.flat()],{encoding:'utf8',timeout:60000,maxBuffer:2*1024*1024})
  assert.ifError(p.error); assert.equal(p.status,code,p.stdout+p.stderr); assert.equal(p.stderr,'')
  return p.stdout.trimEnd().split('\n')
}
let comparisons=0,controls=0
const a='11'.repeat(31)+'10', b='21'+'11'.repeat(30)+'10', near='11'.repeat(31)+'11', absent='33'.repeat(32)
for(const second of [b,near]){
  const t=new MerklePatriciaTrie({useKeyHashing:false})
  await t.put(bytes(a),bytes('01')); await t.put(bytes(second),bytes('02'))
  const first=await proofRequest(t,bytes(a))
  const bag=[...new Set([...first.proof,...(await proofRequest(t,bytes(second))).proof])]
  const initial=first.root
  const values=new Map([[a,'01'],[second,'02']])
  const writes=[],roots=[]
  for(let i=1;i<=72;i++){
    const key=i%2?a:second, old=values.get(key)
    const value=i%3===0?'03':(BigInt(i)+(1n<<248n)).toString(16).padStart(64,'0')
    writes.push([key,old,value]); values.set(key,value)
    await t.put(bytes(key),bytes(value)); roots.push(hex(t.root()))
  }
  assert.equal(roots.at(-1),second===b?'c193ca18a6e3dc67081dc569c9593cd28fe2b8163a8f3af004c70356b560ee49':'c2e6c3c480933ab18fb6d0b678ac2606c3cccdb40eef86fcc34a5376c9f1ca4c','independent Python full-rebuild root pin')
  const actual=call(initial,bag,writes)
  assert.deepEqual(actual,['root:'+roots.at(-1),...roots]); comparisons+=roots.length
  const refuse=(w,expected,bg=bag)=>{assert.deepEqual(call(initial,bg,w),[expected]);controls++}
  assert.deepEqual(call(initial,bag,[]),['root:'+initial]);controls++
  refuse([writes[0],[a,'01','04']],'witness:old-value-mismatch')
  refuse([[a,'01','']],'unsupported:deletion-not-yet')
  refuse([[absent,'','01']],'unsupported:insertion-not-yet')
  refuse(writes,'witness:missing-referenced-node',bag.filter(n=>hex(keccak(bytes(n)))!==initial))
  refuse(Array(257).fill(writes[0]),'resourceLimit')
  assert.deepEqual(call(initial,bag,writes,'--not-opted-in',2),['inputError:explicit-experimental-opt-in-required']);controls++
}
assert.equal(comparisons,144);assert.equal(controls,14)
console.log(JSON.stringify({comparisons,controls,executableSha256:digest(readFileSync(bin))}))
