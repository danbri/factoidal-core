/** Test-only composition of direct deletion and the existing nested CREATE fixture.
 * Expected roots were independently calculated with canonical RLP/MPT and OpenSSL Keccak.
 * The signature is a public synthetic fixture (key 2), never broadcast.
 */
import assert from 'node:assert/strict'
import {spawnSync} from 'node:child_process'
import {mkdtempSync,writeFileSync,rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {buildTransactionLists} from './transaction-lists.mjs'
import {buildStateWitness,checkStateWitness,checkSources,clone,bytes,hex,RLP,keccak,nat,fixed,bytesToBigInt,ecrecover,publicToAddress} from './oracle.mjs'

checkSources()
const roots={
  pre:'d0e850d19f7b11efd5c17323f0a8683897bc25a5b8f9688c58bd07e357c9d767',
  deleted:'2086e1a78c4756e384e2c8028ef4e45e002bbfe0c37b244930867dff146d2410',
  recreated:'1acd3a92937a5ee79425d50fba4d4389a13706aa5f1053161eb08cbacbc22a88',
  stale:'71b21e51693923e06ce44be9ae050576bbe9de8e69d3b989e3504e5f4613a0ba',
  lost:'6d04ce03fa7149fd15c27c608cf611f074723147e32a587bf725573fc88992ab'
}
const signer=BigInt('0x2b5ad5c4795c026514f8317c7a215e218dccd6cf').toString()
const creator='193',coinbase='196',target='1282900946827683926337994319681257826831656668961'
assert.equal(bytesToBigInt(keccak(RLP.encode([fixed(193n,20),nat(1n)])).slice(12)).toString(),target)
const raw='f85f090582520894e0b7449f26b95a39b953d1221d1bd325e6d9cf21808025a0c866db87fd6dc03449ffdf70c5b0e81f9eef04444da09e4756ce30dc9e67940fa04cf357ae9f32dec16a2c5e6d71abd546b39f6b4803d5151e11b116c417b08468'
assert.equal(hex(keccak(bytes(raw))),'1afd69a2f6a28c40458fac9c7cd605ecf3e5cbae912defc2388762a3d377f63b')
const fields=RLP.decode(bytes(raw))
assert.equal(hex(RLP.encode(fields)),raw)
assert.deepEqual(fields.slice(0,6).map(hex),[hex(nat(9n)),hex(nat(5n)),hex(nat(21000n)),hex(fixed(target,20)),'',''])
assert.equal(bytesToBigInt(fields[6]),37n)
const domain=keccak(RLP.encode([...fields.slice(0,6),nat(1n),bytes(''),bytes('')]))
assert.equal(bytesToBigInt(publicToAddress(ecrecover(domain,27n,fixed(bytesToBigInt(fields[7]),32),fixed(bytesToBigInt(fields[8]),32)))).toString(),signer)
const seed=(await buildTransactionLists()).find(t=>t.id==='single-blobhash')
assert(seed)
const initial=clone(seed.baseline.accounts)
const get=(xs,address)=>{const found=xs.find(x=>x.address===address);assert(found,address);return found}
get(initial,creator).codeHex='65602a600255005f526006601a5ff05000'
const slots=[{key:'5',value:'123'},{key:'6',value:'0'}]
initial.push({address:target,exists:true,balance:'0',nonce:'0',codeHex:'',storage:slots})
const hidden={address:'500',exists:true,balance:'3',nonce:'1',codeHex:'',storage:[]}
const before=await buildStateWitness([...initial,hidden])
assert.equal(before.stateRoot,roots.pre)
await checkStateWitness(before,[...initial,hidden])
const deleted=clone(initial)
Object.assign(get(deleted,signer),{nonce:'10',balance:'999999999895000'})
Object.assign(get(deleted,coinbase),{balance:'63011'})
Object.assign(get(deleted,target),{exists:false,storage:[]})
const deletedWitness=await buildStateWitness([...deleted,hidden])
assert.equal(deletedWitness.stateRoot,roots.deleted)
await checkStateWitness(deletedWitness,[...deleted,hidden])
const final=clone(deleted)
const secondSender=seed.baseline.transactions[0].transaction.sender
assert.notEqual(secondSender,signer)
Object.assign(get(final,secondSender),{nonce:'8',balance:'999999999493276'})
Object.assign(get(final,creator),{nonce:'2',balance:'5007'})
Object.assign(get(final,coinbase),{balance:'288398'})
Object.assign(get(final,target),{exists:true,nonce:'1',storage:[{key:'2',value:'42'}]})
const finalWitness=await buildStateWitness([...final,hidden])
assert.equal(finalWitness.stateRoot,roots.recreated)
await checkStateWitness(finalWitness,[...final,hidden])
const stale=clone(final)
get(stale,target).storage.push({key:'5',value:'123'})
assert.equal((await buildStateWitness([...stale,hidden])).stateRoot,roots.stale)
const lost=clone(final)
get(lost,target).storage=[]
assert.equal((await buildStateWitness([...lost,hidden])).stateRoot,roots.lost)
assert.equal(new Set(Object.values(roots)).size,5)

const probe=fileURLToPath(new URL('../../.lake/build/bin/evm-sparse-settlement-probe',import.meta.url))
const signed=fileURLToPath(new URL('../../.lake/build/bin/evm-raw-signed',import.meta.url))
const flags=['--dangerously-enable-unverified-keccak','--dangerously-enable-unverified-secp256k1']
const dir=mkdtempSync(join(tmpdir(),'reset-create-')), path=join(dir,'input.json')
function call(bin,mode,input){
  writeFileSync(path,JSON.stringify(input))
  const p=spawnSync(bin,[...flags,mode,path],{encoding:'utf8',timeout:240000,maxBuffer:33554432})
  assert.ifError(p.error);assert.equal(p.status,0,p.stdout+p.stderr);assert.equal(p.stderr,'')
  return JSON.parse(p.stdout)
}
const signedRun=x=>call(signed,'--raw-signed-list',x)
const project=x=>call(probe,'--project-signed-list',x)
const cases=[]
let missingProofControls=0
try {
  for(const opened of [[],['6'],['5'],['5','6']]){
    const input={...clone(seed.request),schemaVersion:3,accounts:clone(before.accounts).filter(a=>a.address!==hidden.address),
      transactions:[{rawHex:raw,fuel:'1000'},{rawHex:seed.expected.txBytes[0],fuel:seed.request.transactions[0].fuel}]}
    const witness=get(input.accounts,target)
    witness.storage=witness.storage.filter(s=>opened.includes(s.key))
    input.parentHeader[3]=roots.pre
    input.childHeader[0]=hex(keccak(RLP.encode(input.parentHeader.map(bytes))))
    input.childHeader[10]=hex(nat(96129n))
    input.childHeader[17]=hex(nat(131072n))
    const prefix=clone(input);prefix.transactions.pop()
    prefix.childHeader[10]=hex(nat(21000n));prefix.childHeader[17]=''
    const prefixExpected=clone(deleted)
    get(prefixExpected,target).storage=slots.filter(s=>opened.includes(s.key)).map(s=>({...s,value:'0'}))
    const first=signedRun(prefix)
    assert.equal(first.status,'executed')
    assert.deepEqual(first.accounts,prefixExpected)
    assert.equal(String(first.receipts[0].gasUsed),'21000')
    assert.deepEqual(project(prefix),{status:'projected',root:roots.deleted})
    const expected=clone(final)
    get(expected,target).storage=[...get(prefixExpected,target).storage,{key:'2',value:'42'}]
    const out=signedRun(input)
    assert.equal(out.status,'executed')
    assert.deepEqual(out.accounts,expected)
    assert.equal(out.receipts.length,2)
    assert.equal(String(out.receipts[1].gasUsed),'75129')
    assert.equal(String(out.receipts[1].beneficiaryTip),'225387')
    assert.equal(String(out.receipts[1].blobGasUsed),'131072')
    assert.deepEqual(project(input),{status:'projected',root:roots.recreated})
    const bad=clone(input);get(bad.accounts,target).accountProof=[]
    const refusal=project(bad)
    assert.equal(refusal.status,'indeterminate');assert(!('root' in refusal))
    missingProofControls++
    cases.push({opened,prefixOccurrences:1,occurrences:2,deletedRoot:roots.deleted,root:roots.recreated})
  }
  assert.equal(cases.length,4)
  assert.equal(missingProofControls,4)
  console.log(JSON.stringify({cases,missingProofControls,rootMutationControls:2,roots}))
} finally {rmSync(dir,{recursive:true,force:true})}
