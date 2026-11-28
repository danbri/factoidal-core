import assert from 'node:assert/strict'
import {spawnSync} from 'node:child_process'
import {mkdtempSync, writeFileSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {buildTransactionLists} from './transaction-lists.mjs'
import {buildStateWitness, checkSources, clone, digest, bytes, hex, RLP, keccak} from './oracle.mjs'
checkSources()
const probe=fileURLToPath(new URL('../../.lake/build/bin/evm-sparse-settlement-probe',import.meta.url))
const signed=fileURLToPath(new URL('../../.lake/build/bin/evm-raw-signed',import.meta.url))
const flags=['--dangerously-enable-unverified-keccak','--dangerously-enable-unverified-secp256k1']
const dir=mkdtempSync(join(tmpdir(),'sparse-settlement-')), path=join(dir,'input.json')
function call(bin,mode,input,opts=flags,exit=0){
  writeFileSync(path,JSON.stringify(input))
  const p=spawnSync(bin,[...opts,mode,path],{encoding:'utf8',timeout:240000,maxBuffer:33554432})
  assert.ifError(p.error);assert.equal(p.status,exit,p.stdout+p.stderr);assert.equal(p.stderr,'')
  return JSON.parse(p.stdout)
}
function structural(initial,final){
  assert.deepEqual(initial.map(w=>w.address),final.map(w=>w.address))
  for(let i=0;i<initial.length;i++){
    const a=initial[i], b=final[i]
    assert.deepEqual(a.storage.map(s=>s.key),b.storage.map(s=>s.key))
    if(a.exists!==b.exists) return a.exists?'account-deletion-not-yet':'account-insertion-not-yet'
    if(!a.exists)continue
    for(let j=0;j<a.storage.length;j++){
      const old=BigInt(a.storage[j].value),value=BigInt(b.storage[j].value)
      if(old!==value){
        if(old===0n)return 'storage-insertion-not-yet'
        if(value===0n)return 'storage-deletion-not-yet'
      }
    }
  }
  return null
}
function request(test){
  return {...test.request,schemaVersion:3,transactions:test.request.transactions.map((t,i)=>({rawHex:test.expected.txBytes[i],fuel:t.fuel}))}
}
try {
  const tests=await buildTransactionLists()
  const roots=[],refusals=[],executionRefusals=[]
  let signedOccurrences=0,controls=0
  for(const test of tests){
    const input=request(test);signedOccurrences+=input.transactions.length
    const baseline=call(signed,'--raw-signed-list',input)
    const actual=call(probe,'--project-signed-list',input)
    assert.equal(baseline.status,test.expected.status,test.id)
    if(test.category!=='execution'){
      assert.equal(baseline.index,test.expected.index,test.id)
      assert.equal(baseline.reason,test.expected.reason,test.id)
      assert.equal(actual.status,baseline.status,test.id)
      assert.equal(actual.index,baseline.index,test.id)
      assert.equal(actual.reason,baseline.reason,test.id)
      assert(!('root' in actual),test.id)
      executionRefusals.push(test.id);continue
    }
    assert.deepEqual(baseline.receipts,test.expected.receipts,test.id)
    const full=await buildStateWitness(baseline.accounts)
    assert.equal('0x'+full.stateRoot,test.expected.stateRoot,test.id+' reference full root')
    const boundary=structural(test.baseline.accounts,baseline.accounts)
    if(boundary){
      assert.deepEqual(actual,{status:'projectionRefused',reason:'unsupported:'+boundary},test.id)
      refusals.push({id:test.id,reason:boundary})
    }else{
      assert.deepEqual(actual,{status:'projected',root:full.stateRoot},test.id)
      roots.push({id:test.id,root:actual.root})
    }
  }
  assert.equal(tests.length,36);assert.equal(signedOccurrences,344)
  assert.equal(executionRefusals.length,6)
  assert.equal(roots.length+refusals.length,30)
  assert(roots.length>=10,'nonvacuous projection coverage')
  assert(refusals.some(r=>r.reason==='storage-insertion-not-yet'))
  assert(refusals.some(r=>r.reason==='storage-deletion-not-yet'))
  const original=request(tests.find(t=>t.id==='single-blobhash'))
  for(const mutate of [
    x=>{x.accounts[0].accountProof=[]},
    x=>{x.parentHeader[3]='ff'.repeat(32);x.childHeader[0]=hex(keccak(RLP.encode(x.parentHeader.map(bytes))))},
    x=>{x.accounts[0].codeHex+='00'}
  ]){
    const bad=clone(original);mutate(bad)
    const result=call(probe,'--project-signed-list',bad)
    assert.equal(result.status,'indeterminate');assert.equal(result.index,null);assert(!('root' in result));controls++
  }
  assert.equal(call(probe,'--project-signed-list',original,[flags[0]],2).status,'inputError');controls++
  const injected=clone(original);injected.transactions[0].sender='0'
  assert.equal(call(probe,'--project-signed-list',injected,flags,2).status,'inputError');controls++
  console.log(JSON.stringify({signedOccurrences,rootComparisons:roots.length,structuralRefusals:refusals,executionRefusals,controls,roots,executableSha256:digest(readFileSync(probe)),baselineSha256:digest(readFileSync(signed))}))
}finally{rmSync(dir,{recursive:true,force:true})}
