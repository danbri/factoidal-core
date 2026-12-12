/** Independent test only. No reference-client answers enter the Lean runner. */
import assert from 'node:assert/strict';
import {buildTransactionLists} from './transaction-lists.mjs';
import {bytes, hex, nat, fixed, keccak, RLP, MerklePatriciaTrie, checkSources} from './oracle.mjs';
import {spawnSync} from 'node:child_process';
import {writeFileSync,mkdtempSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
const binary=process.argv[2];
assert(binary);
const directory=mkdtempSync(join(tmpdir(),'ordered-commitment-'));
const path=join(directory,'request.json');
const flags=['--dangerously-enable-unverified-keccak','--dangerously-enable-unverified-secp256k1'];
const run=(mode,value)=>{
  writeFileSync(path,JSON.stringify(value));
  const p=spawnSync(binary,[...flags,mode,path],{encoding:'utf8',timeout:240000,maxBuffer:33554432});
  assert.equal(p.status,0,p.stderr||p.stdout||String(p.error));
  return JSON.parse(p.stdout);
};
const normalized=value=>hex(bytes(value));
// Independent integer bitset formulation, rather than the Lean byte-array fold.
function referenceBloom(receipts) {
  let bloom=0n;
  for (const receipt of receipts) for (const log of receipt.logs) {
    for (const value of [fixed(log.address,20), ...log.topics.map(t=>fixed(t,32))]) {
      const hash=keccak(value);
      for(let offset=0;offset<6;offset+=2)
        bloom |= 1n << BigInt(((hash[offset]<<8)|hash[offset+1])&2047);
    }
  }
  return hex(fixed(bloom,256));
}
let checked=0, refused=0, occurrences=0, rootMutations=0, rootCases=0;
let zeroBlooms=0, nonzeroBlooms=0, bloomMutations=0;
let jointChecked=0, jointRefused=0, jointMutations=0, jointOccurrences=0, missingProof=0;
const noCommitments=r=>{for(const field of ['stateRoot','transactionRoot','receiptsRoot','logsBloom']) assert(!Object.hasOwn(r,field),field);};
try {
  checkSources();
  const cases=await buildTransactionLists();
  assert.equal(cases.length,36);
  let selected, zeroSelected, nonzeroSelected, jointSelected, emptySelected;
  for(const c of cases){
    const transactions=c.request.transactions.map((t,i)=>({rawHex:c.expected.txBytes[i],fuel:t.fuel}));
    const request={...c.request,schemaVersion:3,transactions,childHeader:[...c.request.childHeader]};
    assert.equal(transactions.length,c.expected.txBytes.length);
    if(c.category==='execution'){
      request.childHeader[4]=normalized(c.expected.transactionRoot);
      request.childHeader[5]=normalized(c.expected.receiptsRoot);
      request.childHeader[6]=referenceBloom(c.expected.receipts);
      if (/^0+$/.test(request.childHeader[6])) { zeroBlooms++; zeroSelected ??= request; }
      else { nonzeroBlooms++; nonzeroSelected ??= request; }
      const result=run('--checked',request);
      assert.equal(result.status,'commitment-checked',c.id);
      assert.equal(normalized(result.transactionRoot),request.childHeader[4],c.id);
      assert.equal(normalized(result.receiptsRoot),request.childHeader[5],c.id);
      assert.equal(normalized(result.logsBloom),request.childHeader[6],c.id);
      assert.equal(result.receipts,transactions.length,c.id);
      checked++; occurrences+=transactions.length;
      request.childHeader[3]=normalized(c.expected.stateRoot);
      const joint=run('--joint',request);
      assert.equal(joint.status,'joint-commitment-checked',c.id);
      for(const [field,index] of [['stateRoot',3],['transactionRoot',4],['receiptsRoot',5],['logsBloom',6]])
        assert.equal(normalized(joint[field]),request.childHeader[index],c.id+': '+field);
      assert.equal(joint.receipts,transactions.length,c.id);
      jointChecked++; jointOccurrences+=transactions.length;
      if(c.id==='single-blobhash') jointSelected=structuredClone(request);
      if(c.id==='empty-list') emptySelected=structuredClone(request);
      if(transactions.length && !selected) selected=request;
    } else {
      const result=run('--checked',request);
      assert.equal(result.status,c.expected.status,c.id);
      assert.equal(result.index,c.expected.index,c.id);
      assert.equal(result.reason,c.expected.reason,c.id);
      refused++;
      const joint=run('--joint',request);
      assert.equal(joint.status,c.expected.status,c.id);
      assert.equal(joint.index,c.expected.index,c.id);
      assert.equal(joint.reason,c.expected.reason,c.id);
      noCommitments(joint);
      jointRefused++; jointOccurrences+=transactions.length;
    }
  }
  assert(selected && jointSelected && emptySelected);
  // EIP-3675: amend only the constants in copies of retained fixtures.
  // The source fixture bytes and the deliberately restricted old entry stay intact.
  // These still are not complete valid blocks (slot and system effects are outside).
  const emptyOmmers=hex(keccak(RLP.encode([])));
  assert.equal(emptyOmmers,'1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347');
  const relink=request=>{request.childHeader[0]=hex(keccak(RLP.encode(request.parentHeader.map(bytes))));};
  let postMergeAccepted=0, postMergeRefused=0;
  let blockHashAccepted=0, blockHashRefused=0;
  const hashChild=request=>hex(keccak(RLP.encode(request.childHeader.map(bytes))));
  for(const original of [emptySelected,jointSelected]){
    const old=run('--post-merge-joint',original);
    assert.deepEqual(old,{status:'header-constant-refused',reason:'parentConstants'});
    noCommitments(old);postMergeRefused++;
    const request=structuredClone(original);
    request.parentHeader[1]=request.childHeader[1]=emptyOmmers;
    relink(request);
    assert(!/^0+$/.test(request.childHeader[13]),'retain nonzero PREVRANDAO');
    const result=run('--post-merge-joint',request);
    assert.equal(result.status,'post-merge-constants-checked');
    for(const [field,index] of [['stateRoot',3],['transactionRoot',4],['receiptsRoot',5],['logsBloom',6]])
      assert.equal(normalized(result[field]),request.childHeader[index],field);
    assert.equal(result.receipts,request.transactions.length);
    postMergeAccepted++;
    request.blockHash=hashChild(request);
    const bound=run('--block-hash-joint',request);
    assert.deepEqual(bound,{...result,status:'block-hash-checked'});
    blockHashAccepted++;
    for(const [digest,reason] of [
      [(request.blockHash[0]==='0'?'1':'0')+request.blockHash.slice(1),'hashMismatch'],
      [request.blockHash.slice(2),'hashWidth'],['00'+request.blockHash,'hashWidth']]){
      const refusal=run('--block-hash-joint',{...request,blockHash:digest});
      assert.deepEqual(refusal,{status:'block-hash-refused',reason});
      noCommitments(refusal);blockHashRefused++;
    }
    const altered=structuredClone(request);
    altered.childHeader[12]=altered.childHeader[12]==='ab'?'cd':'ab';
    const refusal=run('--block-hash-joint',altered);
    assert.deepEqual(refusal,{status:'block-hash-refused',reason:'hashMismatch'});
    noCommitments(refusal);blockHashRefused++;
    altered.blockHash=hashChild(altered);
    assert.notEqual(altered.blockHash,request.blockHash);
    assert.deepEqual(run('--block-hash-joint',altered),bound);
    blockHashAccepted++;
    const malformed=structuredClone(request);
    malformed.childHeader[12]='ab'.repeat(33);
    malformed.blockHash=hashChild(malformed);
    const malformedResult=run('--block-hash-joint',malformed);
    assert.deepEqual(malformedResult,{status:'header-encoding-refused'});
    noCommitments(malformedResult);blockHashRefused++;
    for(const [header,reason] of [['parentHeader','parentConstants'],['childHeader','childConstants']]){
      for(const [index,value] of [[1,'00'.repeat(32)],[7,'01'],[14,'00'.repeat(7)+'01'],[7,'00'],[14,'00'.repeat(7)]]){
        const changed=structuredClone(request);
        changed[header][index]=value;
        if(header==='parentHeader') relink(changed);
        const refusal=run('--post-merge-joint',changed);
        assert.deepEqual(refusal,{status:'header-constant-refused',reason});
        noCommitments(refusal);postMergeRefused++;
      }
    }
  }
  assert.deepEqual({postMergeAccepted,postMergeRefused},{postMergeAccepted:2,postMergeRefused:22});
  console.log(JSON.stringify({postMergeAccepted,postMergeRefused}));
  assert.deepEqual({blockHashAccepted,blockHashRefused},{blockHashAccepted:4,blockHashRefused:10});
  console.log(JSON.stringify({blockHashAccepted,blockHashRefused}));
  // Falsify composition at the outer entry, not merely the inner checker:
  // a correctly recomputed digest must not authorise wrong commitments.
  const composition=structuredClone(jointSelected);
  composition.parentHeader[1]=composition.childHeader[1]=emptyOmmers;
  relink(composition);
  composition.blockHash=hashChild(composition);
  assert.equal(run('--block-hash-joint',composition).status,'block-hash-checked');
  let boundCommitmentRefusals=0, boundWitnessRefusals=0;
  for(const [index,reason] of [[3,'stateRootMismatch'],[4,'transactionRootMismatch'],[5,'receiptRootMismatch'],[6,'logsBloomMismatch']]){
    const changed=structuredClone(composition);
    const old=changed.childHeader[index];
    changed.childHeader[index]=(old[0]==='0'?'1':'0')+old.slice(1);
    changed.blockHash=hashChild(changed);
    assert.notEqual(changed.blockHash,composition.blockHash);
    const inner=run('--joint',changed);
    assert.equal(inner.status,'commitment-refused');
    assert(inner.reason.includes(reason),inner.reason);
    const outer=run('--block-hash-joint',changed);
    assert.deepEqual(outer,inner);
    noCommitments(outer);
    boundCommitmentRefusals++;
  }
  const absent=structuredClone(composition);
  assert(absent.accounts[0].accountProof.length>0);
  absent.accounts[0].accountProof=[];
  const innerMissing=run('--joint',absent);
  assert.equal(innerMissing.status,'indeterminate');
  const outerMissing=run('--block-hash-joint',absent);
  assert.deepEqual(outerMissing,innerMissing);
  noCommitments(outerMissing);
  boundWitnessRefusals++;
  // Search only in test data, bounded and deterministic. A leading zero is
  // significant to the wire width even though it does not change the integer.
  const leading=structuredClone(emptySelected);
  leading.parentHeader[1]=leading.childHeader[1]=emptyOmmers;
  relink(leading);
  let found=false;
  for(let i=0;i<4096;i++){
    leading.childHeader[12]=i.toString(16).padStart(4,'0');
    leading.blockHash=hashChild(leading);
    if(leading.blockHash.startsWith('00')){found=true;break;}
  }
  assert(found,'no leading-zero digest found in bounded fixture search');
  assert.equal(leading.blockHash.length,64);
  const leadingGood=run('--block-hash-joint',leading);
  assert.equal(leadingGood.status,'block-hash-checked');
  for(const [field,index] of [['stateRoot',3],['transactionRoot',4],['receiptsRoot',5],['logsBloom',6]])
    assert.equal(normalized(leadingGood[field]),leading.childHeader[index],field);
  assert.equal(leadingGood.receipts,0);
  let leadingWidthRefusals=0;
  for(const digest of [leading.blockHash.slice(2),'00'+leading.blockHash]){
    assert.equal(BigInt('0x'+digest),BigInt('0x'+leading.blockHash));
    const result=run('--block-hash-joint',{...leading,blockHash:digest});
    assert.deepEqual(result,{status:'block-hash-refused',reason:'hashWidth'});
    noCommitments(result);
    leadingWidthRefusals++;
  }
  assert.deepEqual({boundCommitmentRefusals,boundWitnessRefusals,leadingWidthRefusals},
    {boundCommitmentRefusals:4,boundWitnessRefusals:1,leadingWidthRefusals:2});
  console.log(JSON.stringify({boundPositive:1,boundCommitmentRefusals,boundWitnessRefusals,
    leadingPositive:1,leadingWidthRefusals,leadingExtraData:leading.childHeader[12],leadingHash:leading.blockHash}));
  // External anchor must bind the parent itself, not just a self-consistent
  // pair of newly supplied headers. This is not yet an authenticated CL anchor.
  let anchorPositive=0, anchorRefused=0, anchorDownstream=0, unanchoredControls=0;
  for(const original of [emptySelected,jointSelected]){
    const request=structuredClone(original);
    request.parentHeader[1]=request.childHeader[1]=emptyOmmers;
    relink(request);
    request.expectedParentHash=request.childHeader[0];
    request.blockHash=hashChild(request);
    const baseline=run('--block-hash-joint',request);
    assert.equal(baseline.status,'block-hash-checked');
    assert.deepEqual(run('--parent-bound-joint',request),{...baseline,status:'parent-bound-block-hash-checked'});
    anchorPositive++;
    for(const [anchor,reason] of [
      [request.expectedParentHash.slice(2),'parentHashWidth'],
      ['00'+request.expectedParentHash,'parentHashWidth'],
      [(request.expectedParentHash[0]==='0'?'1':'0')+request.expectedParentHash.slice(1),'parentHashMismatch']]){
      const refusal=run('--parent-bound-joint',{...request,expectedParentHash:anchor});
      assert.deepEqual(refusal,{status:'parent-anchor-refused',reason});
      noCommitments(refusal);anchorRefused++;
    }
    const substituted=structuredClone(request);
    substituted.parentHeader[12]=substituted.parentHeader[12]==='ab'?'cd':'ab';
    relink(substituted);
    substituted.blockHash=hashChild(substituted);
    assert.notEqual(substituted.childHeader[0],request.expectedParentHash);
    assert.deepEqual(run('--block-hash-joint',substituted),baseline);
    unanchoredControls++;
    const wrongParent=run('--parent-bound-joint',substituted);
    assert.deepEqual(wrongParent,{status:'parent-anchor-refused',reason:'parentHashMismatch'});
    noCommitments(wrongParent);anchorRefused++;
    substituted.expectedParentHash=substituted.childHeader[0];
    assert.deepEqual(run('--parent-bound-joint',substituted),{...baseline,status:'parent-bound-block-hash-checked'});
    anchorPositive++;
    const malformed=structuredClone(request);
    malformed.parentHeader[12]='ab'.repeat(33);
    const invalid=run('--parent-bound-joint',malformed);
    assert.deepEqual(invalid,{status:'parent-anchor-refused',reason:'parentHeader'});
    noCommitments(invalid);anchorRefused++;
    const badChild=structuredClone(request);
    badChild.blockHash=(badChild.blockHash[0]==='0'?'1':'0')+badChild.blockHash.slice(1);
    const downstream=run('--parent-bound-joint',badChild);
    assert.deepEqual(downstream,{status:'block-hash-refused',reason:'hashMismatch'});
    noCommitments(downstream);anchorDownstream++;
  }
  const absentAnchorWitness=structuredClone(composition);
  absentAnchorWitness.expectedParentHash=absentAnchorWitness.childHeader[0];
  absentAnchorWitness.accounts[0].accountProof=[];
  const noWitness=run('--parent-bound-joint',absentAnchorWitness);
  assert.equal(noWitness.status,'indeterminate');
  assert.deepEqual(noWitness,run('--block-hash-joint',absentAnchorWitness));
  noCommitments(noWitness);anchorDownstream++;
  assert.deepEqual({anchorPositive,anchorRefused,anchorDownstream,unanchoredControls},
    {anchorPositive:4,anchorRefused:10,anchorDownstream:3,unanchoredControls:2});
  console.log(JSON.stringify({anchorPositive,anchorRefused,anchorDownstream,unanchoredControls}));
  // EIP-4895: ordered MPT over RLP records, keyed by LIST POSITION.
  // Nonempty withdrawals cannot be treated as settled by the transaction-only runner.
  const withdrawalsRoot=async (rows,globalKeys=false)=>{
    const trie=new MerklePatriciaTrie({useKeyHashing:false});
    for(const [i,w] of rows.entries()){
      const encoded=RLP.encode([nat(BigInt(w.index)),nat(BigInt(w.validatorIndex)),bytes(w.addressHex),nat(BigInt(w.amount))]);
      await trie.put(RLP.encode(nat(globalKeys?BigInt(w.index):i)),encoded);
    }
    return hex(trie.root());
  };
  let withdrawalsPositive=0,withdrawalsMismatch=0,withdrawalsUnavailable=0,withdrawalsShape=0;
  const emptyRoot=await withdrawalsRoot([]);
  assert.equal(emptyRoot,hex(keccak(Uint8Array.of(0x80))));
  const wreq=structuredClone(composition);
  wreq.expectedParentHash=wreq.childHeader[0];
  wreq.withdrawals=[];
  wreq.childHeader[16]=emptyRoot;
  wreq.blockHash=hashChild(wreq);
  const prior=run('--parent-bound-joint',wreq);
  assert.equal(prior.status,'parent-bound-block-hash-checked');
  assert.deepEqual(run('--withdrawals-bound-joint',wreq),{...prior,status:'empty-withdrawals-bound-checked'});
  withdrawalsPositive++;
  const wrows=[
    {index:'127',validatorIndex:'128',addressHex:'00'+'12'.repeat(19),amount:'1'},
    {index:'128',validatorIndex:'18446744073709551615',addressHex:'34'.repeat(20),amount:'18446744073709551615'}
  ];
  const wroot=await withdrawalsRoot(wrows);
  // Independent Python/OpenSSL fixed two-leaf branch known answers.
  assert.equal(wroot,'bd6deb7afdce9b4e7ba2c950a575907c114756cf44b740ca6b6be524734b8eb0');
  assert.equal(await withdrawalsRoot(wrows,true),'54971d7e97db06bcde3cfcdb69dac64fc445425da33858629bb4bafb4c320c2d');
  const wmut=structuredClone(wrows); wmut[0].amount='2';
  assert.equal(await withdrawalsRoot(wmut),'79bb2ecee498b6c04a01fa4cb963654bce2fa5c1653bbc30044450a1ba8fec5f');
  assert.equal(await withdrawalsRoot([...wrows].reverse()),'fa225ff78d8d96c9b523c271fa88c47ae5b9c87a67f1953b2150996603e38817');
  const checkWithdrawals=(rows,root,status,reason)=>{
    const req=structuredClone(wreq);
    req.withdrawals=rows; req.childHeader[16]=root; req.blockHash=hashChild(req);
    const result=run('--withdrawals-bound-joint',req);
    assert.deepEqual(result,{status,reason}); noCommitments(result);
  };
  checkWithdrawals([],wroot,'withdrawal-refused','withdrawalRootMismatch');withdrawalsMismatch++;
  for(const rows of [wrows,wmut,[...wrows].reverse()]){
    checkWithdrawals(rows,await withdrawalsRoot(rows),'indeterminate','withdrawalStateUnavailable');withdrawalsUnavailable++;
  }
  for(const [rows,root] of [[wrows,emptyRoot],[wrows,await withdrawalsRoot(wrows,true)],[wmut,wroot],[[...wrows].reverse(),wroot]]){
    checkWithdrawals(rows,root,'withdrawal-refused','withdrawalRootMismatch');withdrawalsMismatch++;
  }
  for(const [field,value] of [['index','18446744073709551616'],['validatorIndex','18446744073709551616'],['amount','0'],['amount','18446744073709551616'],['addressHex','12'.repeat(19)],['addressHex','12'.repeat(21)]]){
    const rows=structuredClone(wrows);rows[0][field]=value;
    checkWithdrawals(rows,wroot,'withdrawal-refused','withdrawalShape');withdrawalsShape++;
  }
  checkWithdrawals(Array(17).fill(wrows[0]),wroot,'withdrawal-refused','withdrawalShape');withdrawalsShape++;
  assert.deepEqual({withdrawalsPositive,withdrawalsMismatch,withdrawalsUnavailable,withdrawalsShape},
    {withdrawalsPositive:1,withdrawalsMismatch:5,withdrawalsUnavailable:3,withdrawalsShape:7});
  console.log(JSON.stringify({withdrawalsPositive,withdrawalsMismatch,withdrawalsUnavailable,withdrawalsShape,wroot,emptyRoot}));
  for(const [index,reason] of [[3,'stateRootMismatch'],[4,'transactionRootMismatch'],[5,'receiptRootMismatch'],[6,'logsBloomMismatch']]){
    const request=structuredClone(jointSelected);
    const old=request.childHeader[index];
    request.childHeader[index]=(old[0]==='0'?'1':'0')+old.slice(1);
    const result=run('--joint',request);
    assert.equal(result.status,'commitment-refused');
    assert(result.reason.includes(reason),result.reason);
    noCommitments(result);
    jointMutations++;
  }
  const bad=structuredClone(jointSelected);
  assert(bad.accounts[0].accountProof.length>0);
  bad.accounts[0].accountProof=[];
  const missing=run('--joint',bad);
  assert.equal(missing.status,'indeterminate');
  noCommitments(missing);
  missingProof++;
  for(const index of [4,5]){
    const request=structuredClone(selected);
    const old=request.childHeader[index];
    request.childHeader[index]=(old[0]==='0'?'1':'0')+old.slice(1);
    const result=run('--checked',request);
    assert.equal(result.status,'commitment-refused');
    assert.match(result.reason,index===4?/transactionRootMismatch/:/receiptRootMismatch/);
    rootMutations++;
  }
  assert(zeroSelected && nonzeroSelected);
  for(const original of [zeroSelected, nonzeroSelected]){
    const request=structuredClone(original);
    const old=request.childHeader[6];
    request.childHeader[6]=(old[0]==='0'?'1':'0')+old.slice(1);
    const result=run('--checked',request);
    assert.equal(result.status,'commitment-refused');
    assert.match(result.reason,/logsBloomMismatch/);
    bloomMutations++;
  }
  // Exercise the RLP index boundary (127->128), short/long node cutoff and
  // mixed value sizes with an independently built non-secure trie.
  for(const n of [0,1,2,15,16,17,127,128,129,255,256]){
    const values=Array.from({length:n},(_,i)=>hex(Uint8Array.from({length:1+i%65},(_,j)=>(i*19+j*7)%256)));
    const trie=new MerklePatriciaTrie({useKeyHashing:false});
    for(const [i,v] of values.entries()) await trie.put(RLP.encode(nat(i)),bytes(v));
    const result=run('--root',values);
    assert.equal(result.status,'root');
    assert.equal(normalized(result.root),hex(trie.root()));
    rootCases++;
  }
  assert.equal(run('--root',['']).status,'commitment-refused');
  assert.equal(run('--root',Array(257).fill('01')).status,'commitment-refused');
  assert.deepEqual({checked,refused,occurrences,rootMutations,rootCases},
    {checked:30,refused:6,occurrences:327,rootMutations:2,rootCases:11});
  assert.deepEqual({zeroBlooms,nonzeroBlooms,bloomMutations},{zeroBlooms:20,nonzeroBlooms:10,bloomMutations:2});
  assert.deepEqual({jointChecked,jointRefused,jointOccurrences,jointMutations,missingProof},{jointChecked:30,jointRefused:6,jointOccurrences:344,jointMutations:4,missingProof:1});
  console.log(JSON.stringify({checked,refused,occurrences,rootMutations,rootCases,resourceOrShapeControls:2,zeroBlooms,nonzeroBlooms,bloomMutations,jointChecked,jointRefused,jointOccurrences,jointMutations,missingProof}));
} finally { rmSync(directory,{recursive:true,force:true}); }
