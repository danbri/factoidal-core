import assert from 'node:assert/strict'
import {spawnSync} from 'node:child_process'
import {mkdtempSync, writeFileSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {buildTransactionLists} from './transaction-lists.mjs'
import {buildStateWitness, checkSources, clone, digest, bytes, hex, RLP, keccak, nat, fixed, bytesToBigInt} from './oracle.mjs'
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
  const deletionLifecycle=[];let deletionControls=0
  const storageLifecycle=[];let storageLifecycleControls=0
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
    // EIP-6780: prefunded account created and destroyed in this transaction.
    // The original signed call bytes remain unchanged. All expected balances,
    // gas, and both secure roots are pinned to independent arithmetic/trie reconstruction.
    if(test.id==='single-blobhash'){
      const creator='193',beneficiary='196'
      const created=bytesToBigInt(keccak(RLP.encode([fixed(193n,20),nat(1n)])).slice(12)).toString()
      assert.equal(created,'1282900946827683926337994319681257826831656668961')
      const initial=clone(test.baseline.accounts)
      initial.find(a=>a.address===creator).codeHex='6260c1ff5f526003601d5ff05000'
      const funded={address:created,exists:true,balance:'13',nonce:'0',codeHex:'',storage:[]}
      initial.push(funded)
      const expected=clone(initial)
      const sender=expected.find(a=>a.address===test.baseline.transactions[0].transaction.sender)
      assert.equal(sender.nonce,'7')
      sender.balance='999999999578791';sender.nonce='8'
      const parent=expected.find(a=>a.address===creator)
      parent.balance='5020';parent.nonce='2'
      expected.find(a=>a.address===beneficiary).balance='174089'
      expected[expected.length-1]={...funded,exists:false,balance:'0'}
      const hidden={address:'500',exists:true,balance:'3',nonce:'1',codeHex:'',storage:[]}
      const pre=await buildStateWitness([...initial,hidden])
      const post=await buildStateWitness([...expected,hidden])
      assert.deepEqual([pre.stateRoot,post.stateRoot],[
        '1b129362ff3af4e987bc4250e2c40ada5c59265727e706318d5c154549d1db86',
        '96626133a98a42883c2d35929b9ae136db80d48f721ff414bb9878bab027c052'])
      const variant=clone(input)
      variant.accounts=pre.accounts.filter(a=>a.address!==hidden.address)
      variant.parentHeader[3]=pre.stateRoot
      variant.childHeader[0]=hex(keccak(RLP.encode(variant.parentHeader.map(bytes))))
      variant.childHeader[10]=hex(nat(58026n))
      const settled=call(signed,'--raw-signed-list',variant)
      assert.equal(settled.status,baseline.status)
      assert.deepEqual(settled.accounts,expected)
      assert.equal(settled.receipts.length,1)
      const receipt=settled.receipts[0]
      assert.equal(String(receipt.gasUsed),'58026')
      assert.equal(String(receipt.beneficiaryTip),'174078')
      assert.equal(String(receipt.blobGasUsed),'131072')
      assert.deepEqual(call(probe,'--project-signed-list',variant),{status:'projected',root:post.stateRoot})
      deletionLifecycle.push({id:'prefunded-create-selfdestruct',initialRoot:pre.stateRoot,root:post.stateRoot,occurrences:variant.transactions.length})
      for(const mutate of [
        x=>{x.accounts.find(a=>a.address===created).accountProof=[]},
        x=>{x.accounts=x.accounts.filter(a=>a.address!==created)}
      ]){
        const bad=clone(variant);mutate(bad)
        const refused=call(probe,'--project-signed-list',bad)
        assert.equal(refused.status,'indeterminate');assert(!('root' in refused))
        deletionControls++
      }
    }
    // CREATE initcode writes slot 2, which is not in the supplied account
    // inventory. Both absent and prefunded targets must retain the write.
    if(test.id==='single-blobhash')for(const funded of [false,true]){
      const creator='193',beneficiary='196'
      const created=bytesToBigInt(keccak(RLP.encode([fixed(193n,20),nat(1n)])).slice(12)).toString()
      assert.equal(created,'1282900946827683926337994319681257826831656668961')
      const initial=clone(test.baseline.accounts)
      const code='65602a600255005f526006601a5ff05000'
      initial.find(a=>a.address===creator).codeHex=code
      const target={address:created,exists:funded,balance:funded?'13':'0',nonce:'0',codeHex:'',storage:[]}
      initial.push(target)
      const expected=clone(initial)
      const sender=expected.find(a=>a.address===test.baseline.transactions[0].transaction.sender)
      assert.equal(sender.nonce,'7')
      sender.balance='999999999493276';sender.nonce='8'
      const parent=expected.find(a=>a.address===creator)
      parent.balance='5007';parent.nonce='2'
      expected.find(a=>a.address===beneficiary).balance='225398'
      expected[expected.length-1]={...target,exists:true,nonce:'1',storage:[{key:'2',value:'42'}]}
      const hidden={address:'500',exists:true,balance:'3',nonce:'1',codeHex:'',storage:[]}
      const pre=await buildStateWitness([...initial,hidden])
      const post=await buildStateWitness([...expected,hidden])
      const pins=funded?[
        '9b6ff29efcb3081d6e4e18a82b6fe7ad1252538446d1bb9b0817a4e85bceb0d9',
        '6df9f5bc6c2e7ece6a43a90c7ddc5272d31bec8230732edcf69e69943b3e2851'
      ]:[
        '018565f7d24c9f858b0129f880b8b8336f20b21361a9c5bf6e0a0b90818144f9',
        '1cde9b8a50a0b8534e57d0547108da473cb027d4f2869987f2f8ef8821c21f0f'
      ]
      assert.deepEqual([pre.stateRoot,post.stateRoot],pins)
      // Independently demonstrate that dropping the slot or changing its value
      // changes the root, so matching the root cannot conceal a lost write.
      for(const storage of [[],[{key:'2',value:'43'}]]){
        const wrong=clone(expected);wrong[wrong.length-1].storage=storage
        assert.notEqual((await buildStateWitness([...wrong,hidden])).stateRoot,post.stateRoot)
        storageLifecycleControls++
      }
      const variant=clone(input)
      variant.accounts=pre.accounts.filter(a=>a.address!==hidden.address)
      assert.deepEqual(variant.accounts.find(a=>a.address===created).storage,[])
      variant.parentHeader[3]=pre.stateRoot
      variant.childHeader[0]=hex(keccak(RLP.encode(variant.parentHeader.map(bytes))))
      variant.childHeader[10]=hex(nat(75129n))
      const settled=call(signed,'--raw-signed-list',variant)
      assert.equal(settled.status,baseline.status)
      assert.deepEqual(settled.accounts,expected)
      assert.equal(settled.receipts.length,1)
      assert.equal(String(settled.receipts[0].gasUsed),'75129')
      assert.equal(String(settled.receipts[0].beneficiaryTip),'225387')
      assert.equal(String(settled.receipts[0].blobGasUsed),'131072')
      assert.deepEqual(call(probe,'--project-signed-list',variant),{status:'projected',root:post.stateRoot})
      storageLifecycle.push({funded,initialRoot:pre.stateRoot,root:post.stateRoot,occurrences:variant.transactions.length})
      const missing=clone(variant);missing.accounts=missing.accounts.filter(a=>a.address!==created)
      const refused=call(probe,'--project-signed-list',missing)
      assert.equal(refused.status,'indeterminate');assert(!('root' in refused))
      storageLifecycleControls++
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
  // Independently pinned EIP-7610 collision expectations. Opening a zero slot
  // or a nonzero slot must not change the result for the same authenticated root.
  const collisionCases=[]
  const seed=tests.find(t=>t.id==='single-blobhash')
  const creator='193', created='1282900946827683926337994319681257826831656668961'
  for(const [id,slots,opened] of [
    ['empty-unopened',[],[]],
    ['hidden-unopened',[{key:'2',value:'42'}],[]],
    ['hidden-zero-opened',[{key:'1',value:'0'},{key:'2',value:'42'}],['1']],
    ['visible-nonzero',[{key:'2',value:'42'}],['2']]
  ]){
    const collision=slots.length>0
    const initial=clone(seed.baseline.accounts)
    initial.find(a=>a.address===creator).codeHex='65602a600255005f526006601a5ff05000'
    initial.push({address:created,exists:true,balance:'13',nonce:'0',codeHex:'',storage:slots})
    const hidden={address:'500',exists:true,balance:'3',nonce:'1',codeHex:'',storage:[]}
    const pre=await buildStateWitness([...initial,hidden])
    const prePin=collision?'4f7dc4e4d608d7da34513e1faeeb92a108ce771e521de8f173b270d4e936747b':'9b6ff29efcb3081d6e4e18a82b6fe7ad1252538446d1bb9b0817a4e85bceb0d9'
    const postPin=collision?'a7f73dd571f61ce1277f0f58a268b023c609c8eab64390f6033e22bea556ca7e':'6df9f5bc6c2e7ece6a43a90c7ddc5272d31bec8230732edcf69e69943b3e2851'
    assert.equal(pre.stateRoot,prePin,id+' independent pre-root')
    const variant=request(seed)
    variant.accounts=pre.accounts.filter(a=>a.address!==hidden.address)
    const target=variant.accounts.find(a=>a.address===created)
    target.storage=target.storage.filter(s=>opened.includes(s.key))
    variant.parentHeader[3]=pre.stateRoot
    variant.childHeader[0]=hex(keccak(RLP.encode(variant.parentHeader.map(bytes))))
    variant.childHeader[10]=hex(nat(collision?99268n:75129n))
    const settled=call(signed,'--raw-signed-list',variant)
    const projected=call(probe,'--project-signed-list',variant)
    const receipt=settled.receipts?.[0]
    const actual={id,status:settled.status,gas:receipt?.gasUsed,tip:receipt?.beneficiaryTip,nonce:settled.accounts?.find(a=>a.address===created)?.nonce,projected}
    console.error(JSON.stringify({residualCollision:actual}))
    assert.equal(settled.status,seed.expected.status,id)
    assert.equal(String(receipt.gasUsed),collision?'99268':'75129',id)
    assert.equal(String(receipt.beneficiaryTip),collision?'297804':'225387',id)
    assert.equal(String(receipt.blobGasUsed),'131072',id)
    assert.equal(actual.nonce,collision?'0':'1',id)
    assert.deepEqual(projected,{status:'projected',root:postPin},id)
    collisionCases.push(actual)
  }
  // Zero user transactions perform no touches. Preserve authenticated
  // present-but-empty leaves, including storage-only leaves, and absence.
  // Roots independently pinned by the stdlib Python trie oracle.
  const emptyPresenceCases=[]
  let emptyPresenceControls=0
  const emptySeed=tests.find(t=>t.id==='empty-list')
  for(const [id,slots,opened] of [
    ['empty',[],[]],
    ['storage-unopened',[{key:'5',value:'123'}],[]],
    ['storage-zero-opened',[{key:'0',value:'0'},{key:'5',value:'123'}],['0']],
    ['storage-nonzero-opened',[{key:'5',value:'123'}],['5']]
  ]){
    const target={address:'501',exists:true,balance:'0',nonce:'0',codeHex:'',storage:slots}
    const absent={address:'502',exists:false,balance:'0',nonce:'0',codeHex:'',storage:[]}
    const live={address:'503',exists:true,balance:'9',nonce:'1',codeHex:'',storage:[]}
    const hidden={address:'500',exists:true,balance:'3',nonce:'1',codeHex:'',storage:[]}
    const pre=await buildStateWitness([target,absent,live,hidden])
    const pin=slots.length?'97686813b3cb884bab8b00c7569ee949aa3e6d29b57a85133892c4c9c1b9f042':
      'eb037fabb73fbbe659338d434af64d375af8bd14f78efaa432e6d46f47f0d55c'
    assert.equal(pre.stateRoot,pin,id)
    assert.notEqual(pre.stateRoot,'1dd936a431d1fb47965b874d1f7937c3342f0eb94ca590f380b356d3886df58e')
    const variant=request(emptySeed)
    assert.equal(variant.transactions.length,0)
    variant.accounts=pre.accounts.filter(a=>a.address!==hidden.address)
    variant.accounts[0].storage=variant.accounts[0].storage.filter(s=>opened.includes(s.key))
    variant.parentHeader[3]=pin
    variant.childHeader[0]=hex(keccak(RLP.encode(variant.parentHeader.map(bytes))))
    const settled=call(signed,'--raw-signed-list',variant)
    assert.equal(settled.status,emptySeed.expected.status,id)
    assert.deepEqual(settled.receipts,[],id)
    assert.deepEqual(settled.accounts,[{...target,storage:slots.filter(s=>opened.includes(s.key))},absent,live],id)
    const projected=call(probe,'--project-signed-list',variant)
    assert.deepEqual(projected,{status:'projected',root:pin},id)
    emptyPresenceCases.push({id,root:pin,projected})
    for(const mutate of [
      x=>{x.accounts[0].accountProof=[]},
      x=>{x.accounts[0].codeHex='00'},
      x=>{x.childHeader[10]='01'},
      x=>{x.transactions=request(seed).transactions}
    ]){
      const bad=clone(variant);mutate(bad)
      const result=call(probe,'--project-signed-list',bad)
      assert(!('root' in result),id)
      assert(['rejected','indeterminate'].includes(result.status),id)
      if(bad.transactions.length) assert.equal(result.reason,'authenticated-empty-account-profile',id)
      emptyPresenceControls++
    }
  }
  // A direct STOP transfer has no child effects. Keep the independently
  // authenticated present-empty records across all three signed wire types.
  const ordinary=tests.find(t=>t.id==='ordinary-mixed-types')
  const normal=call(signed,'--raw-signed-list',request(ordinary))
  assert.deepEqual(normal.receipts,ordinary.expected.receipts)
  assert.equal('0x'+(await buildStateWitness(normal.accounts)).stateRoot,ordinary.expected.stateRoot)
  const nonemptyPresenceCases=[]
  let nonemptyPresenceControls=0
  for(const [id,slots,opened] of [
    ['empty',[],[]],
    ['storage-unopened',[{key:'5',value:'123'}],[]],
    ['storage-zero-opened',[{key:'0',value:'0'},{key:'5',value:'123'}],['0']],
    ['storage-nonzero-opened',[{key:'5',value:'123'}],['5']]
  ]){
    const target={address:'501',exists:true,balance:'0',nonce:'0',codeHex:'',storage:slots}
    const hidden={address:'500',exists:true,balance:'3',nonce:'1',codeHex:'',storage:[]}
    const initial=clone(ordinary.baseline.accounts)
    const pre=await buildStateWitness([...initial,target,hidden])
    const post=await buildStateWitness([...normal.accounts,target,hidden])
    const pruned=await buildStateWitness([...normal.accounts,hidden])
    assert.notEqual(post.stateRoot,pruned.stateRoot,id)
    const variant=request(ordinary)
    variant.accounts=pre.accounts.filter(a=>a.address!==hidden.address)
    const admitted=variant.accounts.find(a=>a.address===target.address)
    admitted.storage=admitted.storage.filter(s=>opened.includes(s.key))
    variant.parentHeader[3]=pre.stateRoot
    variant.childHeader[0]=hex(keccak(RLP.encode(variant.parentHeader.map(bytes))))
    const settled=call(signed,'--raw-signed-list',variant)
    assert.equal(settled.status,normal.status,id)
    assert.deepEqual(settled.receipts,ordinary.expected.receipts,id)
    assert.deepEqual(settled.accounts,[...normal.accounts,{...target,storage:slots.filter(s=>opened.includes(s.key))}],id)
    assert.deepEqual(call(probe,'--project-signed-list',variant),{status:'projected',root:post.stateRoot},id)
    nonemptyPresenceCases.push({id,occurrences:variant.transactions.length,pre:pre.stateRoot,root:post.stateRoot})
    const badProof=clone(variant)
    badProof.accounts.find(a=>a.address===target.address).accountProof=[]
    const badResult=call(probe,'--project-signed-list',badProof)
    assert.equal(badResult.status,'indeterminate',id)
    assert(!('root' in badResult),id)
    nonemptyPresenceControls++
    const feeTarget=clone(variant)
    feeTarget.childHeader[2]=hex(fixed(501n,20))
    const feeResult=call(probe,'--project-signed-list',feeTarget)
    assert.equal(feeResult.status,'indeterminate',id)
    assert.equal(feeResult.reason,'authenticated-empty-account-profile',id)
    assert(!('root' in feeResult),id)
    nonemptyPresenceControls++
    for(const code of ['5f00','']){
      const changed=clone(initial)
      const destination=changed.find(a=>a.address==='193')
      destination.codeHex=code
      if(code===''){destination.balance='0';destination.nonce='0'}
      const witness=await buildStateWitness([...changed,target,hidden])
      const candidate=clone(variant)
      candidate.accounts=witness.accounts.filter(a=>a.address!==hidden.address)
      candidate.parentHeader[3]=witness.stateRoot
      candidate.childHeader[0]=hex(keccak(RLP.encode(candidate.parentHeader.map(bytes))))
      // Deletion is journaled; the duplicate nonce must fail at the second entry.
      if(code===''){
        const first=request(tests.find(t=>t.id==='beneficiary-tip-funds-next-sender')).transactions[0]
        candidate.transactions=[first,first]
        candidate.childHeader[10]=hex(nat(42000n))
      }
      const refusal=call(probe,'--project-signed-list',candidate)
      assert.equal(refusal.status,code===''?'rejected':'indeterminate',id)
      assert.equal(refusal.reason,code===''?'invalid-sender-nonce':'authenticated-empty-account-profile',id)
      if(code==='')assert.equal(refusal.index,1,id)
      assert(!('root' in refusal),id)
      nonemptyPresenceControls++
    }
  }
  // A direct zero-value call touches and deletes a present-empty account.
  // Funding the same empty recipient retains the actual new balance. The
  // absent controls have equal final roots but different authenticated inputs.
  const touchedPresenceCases=[]
  let touchedPresenceControls=0
  const zeroSeed=tests.find(t=>t.id==='beneficiary-tip-funds-next-sender')
  for(const [id,source,value,price,tip,postPin] of [
    ['zero',zeroSeed,0n,5n,63000n,'9aad9f413f53ad22f04ce71c2a741204b0407a41dc5c80d26cd86e8b95926639'],
    ['positive',ordinary,3n,7n,105000n,'2228ac784668dba540437d2369ebf338d383cb3ef3b7af817c0a2104e4e098c7']
  ]){
    const decoded=source.request.transactions[0].transaction
    assert.equal(decoded.to,'193');assert.equal(decoded.value,String(value))
    assert.equal(decoded.nonce,'7');assert.equal(decoded.dataHex,'')
    const sender=decoded.sender
    assert.equal(sender,BigInt('0x7e5f4552091a69125d5dfcb7b8c2659029395bdf').toString())
    for(const present of [true,false]){
      const initial=[
        {address:sender,exists:true,balance:'1000000000000000',nonce:'7',codeHex:'',storage:[]},
        {address:'193',exists:present,balance:'0',nonce:'0',codeHex:'',storage:[]},
        {address:'196',exists:true,balance:'11',nonce:'1',codeHex:'',storage:[]},
        {address:'501',exists:true,balance:'0',nonce:'0',codeHex:'',storage:[]}
      ]
      const expected=clone(initial)
      expected[0].nonce='8';expected[0].balance=(1000000000000000n-21000n*price-value).toString()
      expected[1].exists=value!==0n;expected[1].balance=value.toString()
      expected[2].balance=(11n+tip).toString()
      const pre=await buildStateWitness(initial), post=await buildStateWitness(expected)
      const prePin=present?'31c4d6ced4bd1819aa213a4b0c8d8c1adb64a43910e1bc99cf739a7c7e9fd278':
        'b157468853db06187461bf6519440d38be82c7d6ba2219a3984b95b238d15889'
      assert.equal(pre.stateRoot,prePin,id);assert.equal(post.stateRoot,postPin,id)
      const variant=request(ordinary)
      variant.accounts=pre.accounts
      variant.transactions=[request(source).transactions[0]]
      variant.parentHeader[3]=prePin
      variant.childHeader[0]=hex(keccak(RLP.encode(variant.parentHeader.map(bytes))))
      variant.childHeader[10]=hex(nat(21000n))
      const settled=call(signed,'--raw-signed-list',variant)
      assert.equal(settled.status,'executed',id)
      assert.deepEqual(settled.accounts,expected,id)
      assert.deepEqual(settled.receipts,[source.expected.receipts[0]],id)
      assert.deepEqual(call(probe,'--project-signed-list',variant),{status:'projected',root:postPin},id)
      touchedPresenceCases.push({id,present,occurrences:1,pre:prePin,root:postPin})
      const bad=clone(variant);bad.accounts.find(a=>a.address==='193').accountProof=[]
      const refusal=call(probe,'--project-signed-list',bad)
      assert.equal(refusal.status,'indeterminate',id);assert(!('root' in refusal))
      touchedPresenceControls++
      // A duplicate nonce after deletion is rejected in execution order.
      const storageOnly=clone(initial)
      storageOnly[1].exists=true;storageOnly[1].storage=[{key:'5',value:'123'}]
      const committed=await buildStateWitness(storageOnly)
      const blocked=clone(variant);blocked.accounts=committed.accounts
      blocked.accounts.find(a=>a.address==='193').storage=[]
      blocked.transactions=[request(zeroSeed).transactions[0],request(zeroSeed).transactions[0]]
      blocked.childHeader[10]=hex(nat(42000n))
      blocked.parentHeader[3]=committed.stateRoot
      blocked.childHeader[0]=hex(keccak(RLP.encode(blocked.parentHeader.map(bytes))))
      const no=call(probe,'--project-signed-list',blocked)
      assert.equal(no.status,'rejected',id)
      assert.equal(no.reason,'invalid-sender-nonce',id);assert.equal(no.index,1,id);assert(!('root' in no))
      touchedPresenceControls++
    }
  }
  // Positive funding must preserve both opened and opaque storage commitments.
  const fundedStorageCases=[]
  let fundedStorageControls=0
  for(const opened of [[],['6'],['5'],['5','6']]){
    const decoded=ordinary.request.transactions[0].transaction
    assert.equal(decoded.to,'193');assert.equal(decoded.value,'3');assert.equal(decoded.nonce,'7')
    const slots=[{key:'5',value:'123'},{key:'6',value:'0'}]
    const initial=[
      {address:decoded.sender,exists:true,balance:'1000000000000000',nonce:'7',codeHex:'',storage:[]},
      {address:'193',exists:true,balance:'0',nonce:'0',codeHex:'',storage:slots},
      {address:'196',exists:true,balance:'11',nonce:'1',codeHex:'',storage:[]},
      {address:'501',exists:true,balance:'0',nonce:'0',codeHex:'',storage:[]}
    ]
    const expected=clone(initial)
    expected[0].nonce='8';expected[0].balance=(1000000000000000n-21000n*7n-3n).toString()
    expected[1].balance='3';expected[2].balance='105011'
    const pre=await buildStateWitness(initial),post=await buildStateWitness(expected)
    assert.equal(pre.stateRoot,'b3db67c0e12119f70df1daedde66fb26951db12ab8384a5fa692b3f6ffbcccf9')
    assert.equal(post.stateRoot,'234d88b6bc83dd087b6f3b6c2e2280434df54fa54c1d02246b61a248454dd31b')
    const variant=request(ordinary)
    variant.accounts=pre.accounts
    variant.accounts.find(a=>a.address==='193').storage=variant.accounts.find(a=>a.address==='193').storage.filter(s=>opened.includes(s.key))
    variant.transactions=[request(ordinary).transactions[0]]
    variant.parentHeader[3]=pre.stateRoot
    variant.childHeader[0]=hex(keccak(RLP.encode(variant.parentHeader.map(bytes))))
    variant.childHeader[10]=hex(nat(21000n))
    expected[1].storage=slots.filter(s=>opened.includes(s.key))
    const settled=call(signed,'--raw-signed-list',variant)
    assert.equal(settled.status,'executed')
    assert.deepEqual(settled.accounts,expected)
    assert.deepEqual(settled.receipts,[ordinary.expected.receipts[0]])
    assert.deepEqual(call(probe,'--project-signed-list',variant),{status:'projected',root:post.stateRoot})
    fundedStorageCases.push({opened,occurrences:1,pre:pre.stateRoot,root:post.stateRoot})
    const missing=clone(variant);missing.accounts.find(a=>a.address==='193').accountProof=[]
    const missingResult=call(probe,'--project-signed-list',missing)
    assert.equal(missingResult.status,'indeterminate');assert(!('root' in missingResult))
    fundedStorageControls++
    const zero=clone(variant);zero.transactions=[request(zeroSeed).transactions[0],request(zeroSeed).transactions[0]]
    zero.childHeader[10]=hex(nat(42000n))
    const zeroResult=call(probe,'--project-signed-list',zero)
    assert.equal(zeroResult.status,'rejected');assert.equal(zeroResult.reason,'invalid-sender-nonce');assert.equal(zeroResult.index,1);assert(!('root' in zeroResult))
    fundedStorageControls++
    if(opened.length){
      const bad=clone(variant);bad.accounts.find(a=>a.address==='193').storage[0].proof=[]
      const badResult=call(probe,'--project-signed-list',bad)
      assert.equal(badResult.status,'indeterminate');assert(!('root' in badResult))
      fundedStorageControls++
    }
  }
  // A successful final zero-value touch deletes the entire authenticated
  // storage-only leaf, even when some or all storage remains opaque.
  const deletedStorageCases=[],recreatedStorageCases=[]
  let deletedStorageControls=0,recreatedStorageControls=0
  for(const opened of [[],['6'],['5'],['5','6']]){
    const decoded=zeroSeed.request.transactions[0].transaction
    assert.equal(decoded.to,'193');assert.equal(decoded.value,'0');assert.equal(decoded.nonce,'7')
    const slots=[{key:'5',value:'123'},{key:'6',value:'0'}]
    const initial=[
      {address:decoded.sender,exists:true,balance:'1000000000000000',nonce:'7',codeHex:'',storage:[]},
      {address:'193',exists:true,balance:'0',nonce:'0',codeHex:'',storage:slots},
      {address:'196',exists:true,balance:'11',nonce:'1',codeHex:'',storage:[]},
      {address:'501',exists:true,balance:'0',nonce:'0',codeHex:'',storage:[]}
    ]
    const expected=clone(initial)
    expected[0].nonce='8';expected[0].balance=(1000000000000000n-21000n*5n).toString()
    expected[1].exists=false;expected[1].storage=[]
    expected[2].balance='63011'
    const pre=await buildStateWitness(initial),post=await buildStateWitness(expected)
    assert.equal(pre.stateRoot,'b3db67c0e12119f70df1daedde66fb26951db12ab8384a5fa692b3f6ffbcccf9')
    assert.equal(post.stateRoot,'9aad9f413f53ad22f04ce71c2a741204b0407a41dc5c80d26cd86e8b95926639')
    const variant=request(ordinary)
    variant.accounts=pre.accounts
    variant.accounts.find(a=>a.address==='193').storage=variant.accounts.find(a=>a.address==='193').storage.filter(s=>opened.includes(s.key))
    variant.transactions=[request(zeroSeed).transactions[0]]
    variant.parentHeader[3]=pre.stateRoot
    variant.childHeader[0]=hex(keccak(RLP.encode(variant.parentHeader.map(bytes))))
    variant.childHeader[10]=hex(nat(21000n))
    expected[1].storage=slots.filter(s=>opened.includes(s.key)).map(s=>({...s,value:'0'}))
    const settled=call(signed,'--raw-signed-list',variant)
    assert.equal(settled.status,'executed')
    assert.deepEqual(settled.accounts,expected)
    assert.deepEqual(settled.receipts,[zeroSeed.expected.receipts[0]])
    assert.deepEqual(call(probe,'--project-signed-list',variant),{status:'projected',root:post.stateRoot})
    deletedStorageCases.push({opened,occurrences:1,pre:pre.stateRoot,root:post.stateRoot})
    const missing=clone(variant);missing.accounts.find(a=>a.address==='193').accountProof=[]
    const missingResult=call(probe,'--project-signed-list',missing)
    assert.equal(missingResult.status,'indeterminate');assert(!('root' in missingResult))
    deletedStorageControls++
    const nonterminal=clone(variant);nonterminal.transactions.push(request(ordinary).transactions[0])
    nonterminal.childHeader[10]=hex(nat(42000n))
    const early=call(probe,'--project-signed-list',nonterminal)
    assert.equal(early.status,'rejected');assert.equal(early.reason,'invalid-sender-nonce');assert.equal(early.index,1);assert(!('root' in early))
    deletedStorageControls++
    const second=ordinary.request.transactions[1].transaction
    assert.equal(second.sender,decoded.sender);assert.equal(second.nonce,'8');assert.equal(second.to,'193');assert.equal(second.value,'4')
    const recreate=clone(variant)
    recreate.transactions.push(request(ordinary).transactions[1])
    recreate.childHeader[10]=hex(nat(42000n))
    const recreated=clone(initial)
    recreated[0].nonce='9';recreated[0].balance=(1000000000000000n-252004n).toString()
    recreated[1].balance='4';recreated[1].storage=[]
    recreated[2].balance='168011'
    const correct=await buildStateWitness(recreated)
    const stale=clone(recreated);stale[1].storage=slots
    const wrong=await buildStateWitness(stale)
    assert.equal(correct.stateRoot,'e5dfe262eedebc0a4706a85fbb5118c19382034c7fc051c5778cd489d7fc1d3b')
    assert.equal(wrong.stateRoot,'9b3da4d6d5f24af7932dbc9668e785812239689b73e74b4c660e4474b800e3ca')
    assert.notEqual(correct.stateRoot,wrong.stateRoot)
    recreated[1].storage=slots.filter(s=>opened.includes(s.key)).map(s=>({...s,value:'0'}))
    const run=call(signed,'--raw-signed-list',recreate)
    assert.equal(run.status,'executed');assert.deepEqual(run.accounts,recreated)
    assert.deepEqual(run.receipts,[zeroSeed.expected.receipts[0],ordinary.expected.receipts[1]])
    assert.deepEqual(call(probe,'--project-signed-list',recreate),{status:'projected',root:correct.stateRoot})
    recreatedStorageCases.push({opened,occurrences:2,root:correct.stateRoot,staleRoot:wrong.stateRoot})
    const injectedReset=clone(recreate);injectedReset.storageResets=['193']
    assert.equal(call(probe,'--project-signed-list',injectedReset,flags,2).status,'inputError')
    recreatedStorageControls++
    if(opened.length){
      const bad=clone(variant);bad.accounts.find(a=>a.address==='193').storage[0].proof=[]
      const badResult=call(probe,'--project-signed-list',bad)
      assert.equal(badResult.status,'indeterminate');assert(!('root' in badResult))
      deletedStorageControls++
    }
  }
  assert.equal(recreatedStorageCases.length,4)
  assert.equal(recreatedStorageControls,4)
  assert.equal(deletedStorageCases.length,4)
  assert.equal(deletedStorageControls,11)
  assert.equal(fundedStorageCases.length,4)
  assert.equal(fundedStorageControls,11)
  assert.equal(touchedPresenceCases.length,4)
  assert.equal(touchedPresenceControls,8)
  assert.equal(nonemptyPresenceCases.length,4)
  assert.equal(nonemptyPresenceCases.reduce((n,x)=>n+x.occurrences,0),12)
  assert.equal(nonemptyPresenceControls,16)
  assert.equal(emptyPresenceCases.length,4)
  assert.equal(emptyPresenceControls,16)
  assert.equal(collisionCases.length,4)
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
  assert.equal(deletionLifecycle.length,1);assert.equal(deletionLifecycle[0].occurrences,1);assert.equal(deletionControls,2)
  assert.equal(storageLifecycle.length,2);assert.equal(storageLifecycleControls,6)
  assert.equal(storageLifecycle.reduce((n,c)=>n+c.occurrences,0),2)
  console.log(JSON.stringify({recreatedStorageCases,recreatedStorageControls,deletedStorageCases,deletedStorageControls,fundedStorageCases,fundedStorageControls,touchedPresenceCases,touchedPresenceControls,nonemptyPresenceCases,nonemptyPresenceControls,emptyPresenceCases,emptyPresenceControls,collisionCases,accountLifecycle,lifecycleControls,deletionLifecycle,deletionControls,storageLifecycle,storageLifecycleControls,signedOccurrences,rootComparisons:roots.length,structuralRefusals:refusals,executionRefusals,controls,roots,executableSha256:digest(readFileSync(probe)),baselineSha256:digest(readFileSync(signed))}))
}finally{rmSync(dir,{recursive:true,force:true})}
