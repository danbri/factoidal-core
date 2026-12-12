/** Test only; use the existing locked oracle, not runtime protocol logic. */
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {writeFileSync,mkdtempSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {bytes,hex,keccak,RLP,digest,emptyRoot,checkSources} from './oracle.mjs';
const binary=process.argv[2];
assert(binary);
checkSources();
const dir=mkdtempSync(join(tmpdir(),'withdrawal-settlement-'));
const path=join(dir,'request.json');
const generator=fileURLToPath(new URL('./signed-withdrawal-request.py',import.meta.url));
const oracle=fileURLToPath(new URL('./keccak-stdin.mjs',import.meta.url));
const generated=spawnSync('python3',[generator],{env:{...process.env,ETHEREUM_TEST_KECCAK_NODE:oracle},encoding:'utf8',timeout:180000,maxBuffer:1048576});
assert.equal(generated.status,0,generated.stderr||String(generated.error));
assert.equal(digest(generated.stdout),'fd82f7c7fc7c4ae6c2cefe9bbe7d7514986ed46242a3deff09a8664ff982b4ad');
const req=JSON.parse(generated.stdout);
const hashChild=r=>{r.blockHash=hex(keccak(RLP.encode(r.childHeader.map(bytes))));return r;};
const mode='--settled-withdrawals-joint';
const run=(mode,value)=>{
  writeFileSync(path,JSON.stringify(value));
  const p=spawnSync(binary,['--dangerously-enable-unverified-keccak','--dangerously-enable-unverified-secp256k1',mode,path],{encoding:'utf8',timeout:240000,maxBuffer:33554432});
  assert.equal(p.status,0,p.stderr||p.stdout||String(p.error));
  return JSON.parse(p.stdout);
};
const fields=[['stateRoot',3],['transactionRoot',4],['receiptsRoot',5],['logsBloom',6],['withdrawalsRoot',16]];
const noRoots=result=>{for(const [field] of fields) assert(!Object.hasOwn(result,field),field);};
const checked=r=>{
  const result=run(mode,r);
  assert.equal(result.status,'settled-withdrawals-bound-checked',JSON.stringify(result));
  for(const [field,index] of fields) assert.equal(hex(bytes(result[field])),r.childHeader[index],field);
  assert.equal(result.receipts,r.transactions.length);
};
const changed=h=>(h[0]==='0'?'1':'0')+h.slice(1);
let controls=0;
const refuse=(r,status,reason)=>{
  const result=run(mode,r);
  assert.equal(result.status,status,JSON.stringify(result));
  if(reason!==undefined) assert.equal(result.reason,reason,JSON.stringify(result));
  noRoots(result);controls++;
};
try {
  assert.deepEqual(run('--withdrawals-bound-joint',req),{status:'indeterminate',reason:'withdrawalStateUnavailable'});
  const empty=structuredClone(req);
  empty.withdrawals=[];
  empty.childHeader[16]=emptyRoot;
  empty.childHeader[3]='3323b2020e8d92a2a28cc32a4b5d3a686cfc8f8cdf07760151aff9bdb2c2854a';
  hashChild(empty);
  const legacy=run('--withdrawals-bound-joint',empty);
  assert.equal(legacy.status,'empty-withdrawals-bound-checked',JSON.stringify(legacy));
  checked(empty);
  checked(req);
  const missing=structuredClone(req);
  missing.accounts=missing.accounts.filter(a=>a.address!=='0');
  refuse(missing,'indeterminate','withdrawalStateUnavailable');
  const amount=structuredClone(req);amount.withdrawals[0].amount='2';
  refuse(amount,'withdrawal-refused','withdrawalRootMismatch');
  const reordered=structuredClone(req);reordered.withdrawals.reverse();
  refuse(reordered,'withdrawal-refused','withdrawalRootMismatch');
  const zero=structuredClone(req);zero.withdrawals[0].amount='0';
  refuse(zero,'withdrawal-refused','withdrawalShape');
  const badAnchor={...req,expectedParentHash:changed(req.expectedParentHash)};
  refuse(badAnchor,'parent-anchor-refused','parentHashMismatch');
  refuse({...req,blockHash:changed(req.blockHash)},'block-hash-refused','hashMismatch');
  for(const index of [3,4,5,6]){
    const bad=structuredClone(req);bad.childHeader[index]=changed(bad.childHeader[index]);
    refuse(hashChild(bad),'commitment-refused',index===3?'stateRootMismatch':undefined);
  }
  const badProof=structuredClone(req);
  badProof.accounts.find(a=>a.address==='0').accountProof=[];
  const refusal=run(mode,badProof);
  assert.equal(refusal.status,'indeterminate',JSON.stringify(refusal));
  noRoots(refusal);controls++;
  assert.equal(controls,11);
  console.log(JSON.stringify({checked:2,retainedLegacy:2,refusalControls:controls,fixtureSha256:digest(generated.stdout)}));
} finally {rmSync(dir,{recursive:true,force:true});}
