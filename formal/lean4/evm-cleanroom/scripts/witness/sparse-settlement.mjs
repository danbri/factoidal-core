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
  const accountLifecycle=[];let lifecycleControls=0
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
    // New fixtures deliberately retain a leaf whose witness is not supplied.
    // Receipt/fee data and original root are pinned by the retained evidence.
    if(['single-blobhash','empty-list'].includes(test.id)){
      const active=test.id==='single-blobhash', beneficiary='196'
      const initial=clone(test.baseline.accounts), expected=clone(baseline.accounts)
      const hidden={address:'500',exists:true,balance:'3',nonce:'1',codeHex:'',storage:[]}
      const absent={address:beneficiary,exists:false,balance:'0',nonce:'0',codeHex:'',storage:[]}
      const old=initial.find(a=>a.address===beneficiary)
      assert.deepEqual(old,{...absent,exists:true,balance:'11',nonce:'1'})
      initial[initial.indexOf(old)]=clone(absent)
      const final=expected.find(a=>a.address===beneficiary)
      const tip=test.expected.receipts.reduce((sum,r)=>sum+BigInt(r.beneficiaryTip),0n)
      assert.equal(final.balance,(11n+tip).toString())
      assert.equal(final.nonce,'1')
      assert.equal(tip,active?81111n:0n)
      expected[expected.indexOf(final)]={...absent,exists:active,balance:tip.toString()}
      const pre=await buildStateWitness([...initial,hidden])
      const post=await buildStateWitness([...expected,hidden])
      // Independent local Python/OpenSSL RLP+MPT reconstruction pins.
      const pins=active?[
        '87ebd8c72288481e874d37a08ebb86313a83e5051c643a13edd9587b148a14de',
        '6e7e7ad51fef3470a9fb51bfea04e6698463460018272175f1dfed127429fcbf'
      ]:[
        '3871752e52963113c1a67a1cd7d91dcdec81efa64b1ea2a5f4df677b3de7e0b0',
        '3871752e52963113c1a67a1cd7d91dcdec81efa64b1ea2a5f4df677b3de7e0b0'
      ]
      assert.deepEqual([pre.stateRoot,post.stateRoot],pins)
      const variant=clone(input)
      variant.accounts=pre.accounts.filter(a=>a.address!==hidden.address)
      variant.parentHeader[3]=pre.stateRoot
      variant.childHeader[0]=hex(keccak(RLP.encode(variant.parentHeader.map(bytes))))
      const settled=call(signed,'--raw-signed-list',variant)
      assert.equal(settled.status,baseline.status)
      assert.deepEqual(settled.receipts,test.expected.receipts)
      assert.deepEqual(settled.accounts,expected)
      assert.deepEqual(call(probe,'--project-signed-list',variant),{status:'projected',root:post.stateRoot})
      accountLifecycle.push({id:test.id,initialRoot:pre.stateRoot,root:post.stateRoot,occurrences:variant.transactions.length})
      if(active)for(const mutate of [
        x=>{x.accounts.find(a=>a.address===beneficiary).accountProof=[]},
        x=>{x.accounts.find(a=>a.address===beneficiary).storage=[{key:'0',proof:[]}]}
      ]){
        const bad=clone(variant);mutate(bad)
        const refused=call(probe,'--project-signed-list',bad)
        assert.equal(refused.status,'indeterminate');assert.equal(refused.index,null);assert(!('root' in refused))
        lifecycleControls++
      }
    }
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
  assert.equal(roots.length,30,'storage deletion must add all four previously refused full-state roots')
  assert(roots.some(r=>r.id==='original-storage-reset'))
  assert.equal(refusals.length,0)
  for(const id of ['refund-reset','exception-middle-keeps-blob-burn','recipient-is-beneficiary','refund-restores-block-gas-pool']) assert(roots.some(r=>r.id===id),id)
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
  assert.equal(accountLifecycle.length,2);assert.equal(lifecycleControls,2)
  assert.equal(accountLifecycle.reduce((n,c)=>n+c.occurrences,0),1)
  console.log(JSON.stringify({accountLifecycle,lifecycleControls,signedOccurrences,rootComparisons:roots.length,structuralRefusals:refusals,executionRefusals,controls,roots,executableSha256:digest(readFileSync(probe)),baselineSha256:digest(readFileSync(signed))}))
}finally{rmSync(dir,{recursive:true,force:true})}
