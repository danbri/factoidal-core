/** Test-only; reuse the already pinned test oracle. */
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {writeFileSync,mkdtempSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {bytes,hex,nat,keccak,RLP,digest,checkSources} from './oracle.mjs';
const binary=process.argv[2]; assert(binary); checkSources();
const dir=mkdtempSync(join(tmpdir(),'beacon-prelude-'));
const path=join(dir,'request.json');
const generator=fileURLToPath(new URL('./beacon-prelude-request.py',import.meta.url));
const oracle=fileURLToPath(new URL('./keccak-stdin.mjs',import.meta.url));
const mode='--beacon-prelude-joint';
const addr=BigInt('0x000f3df6d732807ef1319fb7b8bb8522d0beac02').toString();
const fixtures={};
function fixture(kind) {
  const generated=spawnSync('python3',[generator,kind],{env:{...process.env,ETHEREUM_TEST_KECCAK_NODE:oracle},encoding:'utf8',timeout:180000,maxBuffer:1048576});
  assert.equal(generated.status,0,generated.stderr||String(generated.error));
  fixtures[kind]=digest(generated.stdout);
  return JSON.parse(generated.stdout);
}
function run(m,r) {
  writeFileSync(path,JSON.stringify(r));
  const p=spawnSync(binary,['--dangerously-enable-unverified-keccak','--dangerously-enable-unverified-secp256k1',m,path],{encoding:'utf8',timeout:240000,maxBuffer:33554432});
  assert.equal(p.status,0,p.stderr||p.stdout||String(p.error));
  return JSON.parse(p.stdout);
}
const fields=[['stateRoot',3],['transactionRoot',4],['receiptsRoot',5],['logsBloom',6],['withdrawalsRoot',16]];
function check(r) {
  const result=run(mode,r);
  assert.equal(result.status,'beacon-prelude-withdrawals-bound-checked',JSON.stringify(result));
  for(const [f,i] of fields) assert.equal(hex(bytes(result[f])),r.childHeader[i],f);
  assert.equal(result.receipts,r.transactions.length);
}
const rawMode='--raw-beacon-prelude-joint';
function rawRequest(r) {
  const out=structuredClone(r);
  out.schemaVersion=4;
  out.parentHeaderRlp=hex(RLP.encode(r.parentHeader.map(bytes)));
  out.childHeaderRlp=hex(RLP.encode(r.childHeader.map(bytes)));
  delete out.parentHeader; delete out.childHeader;
  return out;
}
let rawChecked=0, rawControls=0;
function checkRaw(r) {
  const expected=run(mode,r);
  assert.equal(expected.status,'beacon-prelude-withdrawals-bound-checked');
  assert.deepEqual(run(rawMode,rawRequest(r)),expected);
  rawChecked++;
}
function rawRefuse(r,status,which) {
  const result=run(rawMode,r);
  assert.equal(result.status,status,JSON.stringify(result));
  if(which) assert.equal(result.header,which,JSON.stringify(result));
  for(const [f] of fields) assert(!Object.hasOwn(result,f),f);
  rawControls++;
  return result;
}
const bodyMode='--raw-body-beacon-prelude-joint';
const withdrawalFields=r=>r.withdrawals.map(w=>[
  nat(w.index),nat(w.validatorIndex),bytes(w.addressHex),nat(w.amount)]);
function bodyRequest(r,rows=withdrawalFields(r)) {
  const out=rawRequest(r);
  out.schemaVersion=5;
  out.withdrawalsRlp=hex(RLP.encode(rows));
  delete out.withdrawals;
  return out;
}
let bodyChecked=0,bodyControls=0;
function checkBody(r) {
  const expected=run(rawMode,rawRequest(r));
  assert(r.withdrawals.length>0);
  assert.equal(expected.status,'beacon-prelude-withdrawals-bound-checked');
  assert.deepEqual(run(bodyMode,bodyRequest(r)),expected);
  bodyChecked++;
}
function refuseBody(r,status,reason) {
  const result=run(bodyMode,r);
  assert.equal(result.status,status,JSON.stringify(result));
  if(reason) assert.equal(result.reason,reason,JSON.stringify(result));
  for(const [f] of fields) assert(!Object.hasOwn(result,f),f);
  bodyControls++;
}
let controls=0;
function refuse(m,r,status,reason) {
  const result=run(m,r);
  assert.equal(result.status,status,JSON.stringify(result));
  assert.equal(result.reason,reason,JSON.stringify(result));
  for(const [f] of fields) assert(!Object.hasOwn(result,f),f);
  controls++;
}
try {
  const replacement=fixture('replace'); check(replacement);
  const insertion=fixture('insert'), noCode=fixture('no-code');
  check(insertion);
  check(noCode);
  for(const positive of [replacement,insertion,noCode]) checkRaw(positive);
  const trailing=rawRequest(replacement);
  trailing.parentHeaderRlp+='80';
  rawRefuse(trailing,'header-wire-refused','parent');
  const nested=rawRequest(replacement);
  const nestedFields=replacement.childHeader.map(bytes);
  nestedFields[12]=[];
  nested.childHeaderRlp=hex(RLP.encode(nestedFields));
  rawRefuse(nested,'header-wire-refused','child');
  const leading=rawRequest(replacement);
  const leadingFields=replacement.childHeader.map(bytes);
  leadingFields[8]=bytes('00'+replacement.childHeader[8]);
  leading.childHeaderRlp=hex(RLP.encode(leadingFields));
  rawRefuse(leading,'header-wire-refused','child');
  const wrongAnchor=rawRequest(replacement);
  wrongAnchor.expectedParentHash='00'.repeat(32);
  assert.equal(rawRefuse(wrongAnchor,'parent-anchor-refused').reason,'parentHashMismatch');
  const oversized=rawRequest(replacement);
  oversized.childHeaderRlp='00'.repeat(4097);
  assert.equal(rawRefuse(oversized,'indeterminate','child').reason,'header-rlp-resource-limit');
  const conflicting=rawRequest(replacement);
  conflicting.parentHeader=[]; conflicting.childHeader=[];
  assert.deepEqual(run(rawMode,conflicting),run(mode,replacement));
  assert.equal(rawChecked,3); assert.equal(rawControls,5);
  for(const positive of [replacement,insertion,noCode]) checkBody(positive);
  const malformed=bodyRequest(replacement);
  malformed.withdrawalsRlp+='80';
  refuseBody(malformed,'withdrawal-wire-refused');
  const rows=withdrawalFields(replacement);
  const changed=(field,value)=>{
    const copy=structuredClone(rows); copy[0][field]=value;
    return bodyRequest(replacement,copy);
  };
  refuseBody(changed(0,bytes('00')),'withdrawal-wire-refused');
  refuseBody(changed(1,[]),'withdrawal-wire-refused');
  refuseBody(changed(2,bytes('00'.repeat(19))),'withdrawal-wire-refused');
  refuseBody(changed(3,bytes('01'.repeat(9))),'withdrawal-wire-refused');
  refuseBody(changed(3,nat(0)),'withdrawal-wire-refused');
  refuseBody(bodyRequest(replacement,Array.from({length:17},()=>rows[0])),'withdrawal-wire-refused');
  refuseBody(bodyRequest(replacement,[rows[0].slice(0,3)]),'withdrawal-wire-refused');
  refuseBody(changed(3,nat(BigInt(replacement.withdrawals[0].amount)+1n)),'withdrawal-refused','withdrawalRootMismatch');
  const bodyOversized=bodyRequest(replacement);
  bodyOversized.withdrawalsRlp='00'.repeat(4097);
  refuseBody(bodyOversized,'indeterminate','withdrawal-rlp-resource-limit');
  const bodyConflicting=bodyRequest(replacement);
  bodyConflicting.withdrawals=[];
  assert.deepEqual(run(bodyMode,bodyConflicting),run(rawMode,rawRequest(replacement)));
  assert.equal(bodyChecked,3); assert.equal(bodyControls,10);
  refuse(mode,fixture('other-code'),'indeterminate','beacon-roots-code-unavailable');
  refuse('--settled-withdrawals-joint',replacement,'commitment-refused','stateRootMismatch');
  const missing=structuredClone(replacement);
  missing.accounts=missing.accounts.filter(a=>a.address!==addr);
  refuse(mode,missing,'indeterminate','beacon-roots-account-unavailable');
  const missingSlot=structuredClone(replacement);
  missingSlot.accounts.find(a=>a.address===addr).storage.shift();
  refuse(mode,missingSlot,'indeterminate','beacon-roots-storage-unavailable');
  const altered=structuredClone(replacement);
  altered.childHeader[19]='20'.repeat(32);
  altered.blockHash=hex(keccak(RLP.encode(altered.childHeader.map(bytes))));
  refuse(mode,altered,'commitment-refused','stateRootMismatch');
  assert.equal(controls,5);
  console.log(JSON.stringify({checked:3,controls,rawChecked,rawControls,rawConflictingFieldsIgnored:1,bodyChecked,bodyControls,bodyConflictingFieldsIgnored:1,fixtures}));
} finally {rmSync(dir,{recursive:true,force:true});}
