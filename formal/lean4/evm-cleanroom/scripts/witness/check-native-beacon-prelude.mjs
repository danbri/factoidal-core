/** Test-only; reuse the already pinned test oracle. */
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {writeFileSync,mkdtempSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {bytes,hex,nat,keccak,RLP,digest,checkSources,bytesToBigInt,ecrecover,publicToAddress,fixed,verifyProofBag,MerklePatriciaTrie} from './oracle.mjs';
const binary=process.argv[2]; assert(binary); checkSources();
const dir=mkdtempSync(join(tmpdir(),'beacon-prelude-'));
const path=join(dir,'request.json');
const generator=fileURLToPath(new URL('./beacon-prelude-request.py',import.meta.url));
const statefulGenerator=fileURLToPath(new URL('./stateful-replay-request.py',import.meta.url));
const signedGenerator=fileURLToPath(new URL('./signed-replay-request.py',import.meta.url));
const oracle=fileURLToPath(new URL('./keccak-stdin.mjs',import.meta.url));
const mode='--beacon-prelude-joint';
const addr=BigInt('0x000f3df6d732807ef1319fb7b8bb8522d0beac02').toString();
const fixtures={};
function fixture(kind) {
  const generated=spawnSync('python3',[(kind==='stateful'||kind==='wrap'||kind==='bounded')?statefulGenerator:kind==='signed'?signedGenerator:generator,kind],{env:{...process.env,ETHEREUM_TEST_KECCAK_NODE:oracle},encoding:'utf8',timeout:180000,maxBuffer:1048576});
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
const txMode='--raw-transactions-beacon-prelude-joint';
const extractionMode='--raw-transaction-list';
function txRequest(r) {
  const out=bodyRequest(r);
  out.schemaVersion=6;
  out.transactionsRlp=hex(RLP.encode(r.transactions.map(t=>{
    const b=bytes(t.rawHex); return b[0]>=192?RLP.decode(b):b;
  })));
  out.transactionFuels=r.transactions.map(t=>String(t.fuel));
  delete out.transactions;
  return out;
}
let txChecked=0,txControls=0,txExtracted=0;
function checkTx(r) {
  const expected=run(bodyMode,bodyRequest(r));
  assert.equal(expected.status,'beacon-prelude-withdrawals-bound-checked');
  assert.deepEqual(run(txMode,txRequest(r)),expected);
  txChecked++;
}
function refuseTx(r,status,reason) {
  const result=run(txMode,r);
  assert.equal(result.status,status,JSON.stringify(result));
  if(reason) assert.equal(result.reason,reason,JSON.stringify(result));
  for(const [f] of fields) assert(!Object.hasOwn(result,f),f);
  txControls++;
}
function checkExtraction(rows,expected) {
  const fuels=rows.map((_,i)=>String(i+1));
  const result=run(extractionMode,{transactionsRlp:hex(RLP.encode(rows)),transactionFuels:fuels});
  assert.equal(result.status,'transaction-list-extracted',JSON.stringify(result));
  assert.deepEqual(result.rawEntries.map(x=>hex(bytes(x))),expected);
  assert.deepEqual(result.fuels,fuels);
  txExtracted++;
}
const fullMode='--full-cancun-block';
function fullRows(r) {
  const t=txRequest(r);
  return [RLP.decode(bytes(t.childHeaderRlp)), RLP.decode(bytes(t.transactionsRlp)),
    [], RLP.decode(bytes(t.withdrawalsRlp))];
}
function fullRequest(r,rows=fullRows(r)) {
  const out=txRequest(r);
  out.schemaVersion=7;
  out.blockRlp=hex(RLP.encode(rows));
  delete out.childHeaderRlp; delete out.transactionsRlp; delete out.withdrawalsRlp;
  return out;
}
let fullChecked=0,fullControls=0;
function checkFull(r) {
  const expected=run(txMode,txRequest(r));
  assert.equal(expected.status,'beacon-prelude-withdrawals-bound-checked');
  const actual=run(fullMode,fullRequest(r));
  assert.deepEqual(actual,expected);
  for(const [f,i] of fields) assert.equal(hex(bytes(actual[f])),r.childHeader[i],f);
  fullChecked++;
}
function refuseFull(r,status,reason) {
  const result=run(fullMode,r);
  assert.equal(result.status,status,JSON.stringify(result));
  if(reason) assert.equal(result.reason,reason,JSON.stringify(result));
  for(const [f] of fields) assert(!Object.hasOwn(result,f),f);
  fullControls++;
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
  for(const positive of [replacement,insertion,noCode]) checkTx(positive);
  const txConflicting=txRequest(replacement);
  txConflicting.transactions=[];
  assert.deepEqual(run(txMode,txConflicting),run(bodyMode,bodyRequest(replacement)));
  const txTrailing=txRequest(replacement);
  txTrailing.transactionsRlp+='80';
  refuseTx(txTrailing,'transaction-wire-refused','transaction-list-rlp:trailing bytes');
  const txOuter=txRequest(replacement);
  txOuter.transactionsRlp='80';
  refuseTx(txOuter,'transaction-wire-refused','transaction-list-rlp:expected list');
  const txWrapped=txRequest(replacement);
  txWrapped.transactionsRlp=hex(RLP.encode([bytes('c180')]));
  refuseTx(txWrapped,'transaction-wire-refused');
  const txUnknown=txRequest(replacement);
  txUnknown.transactionsRlp=hex(RLP.encode([bytes('04c0')]));
  refuseTx(txUnknown,'indeterminate','transaction-list-type-unavailable');
  const txFuel=txRequest(replacement);
  txFuel.transactionFuels=[];
  refuseTx(txFuel,'indeterminate','transaction-list-fuel-count');
  const txCount=txRequest(replacement);
  txCount.transactionsRlp=hex(RLP.encode(Array.from({length:257},()=>bytes('03c0'))));
  refuseTx(txCount,'indeterminate','transaction-list-resource-limit');
  const txFuelLimit=txRequest(replacement);
  txFuelLimit.transactionFuels=['1000001'];
  refuseTx(txFuelLimit,'indeterminate','transaction-list-resource-limit');
  // These are extraction cases only: no signed-envelope validity is asserted.
  checkExtraction([],[]);
  const mixed=[[bytes('01')],bytes('01c0'),bytes('02c0'),bytes('03c0')];
  checkExtraction(mixed,['c101','01c0','02c0','03c0']);
  const large='03'+'00'.repeat(5000);
  checkExtraction([bytes(large)],[large]);
  assert.equal(txChecked,3); assert.equal(txControls,7); assert.equal(txExtracted,3);
  for(const positive of [replacement,insertion,noCode]) checkFull(positive);
  const fullConflicting=fullRequest(replacement);
  fullConflicting.childHeaderRlp='80'; fullConflicting.transactionsRlp='80';
  fullConflicting.withdrawalsRlp='80'; fullConflicting.childHeader=[];
  fullConflicting.transactions=[]; fullConflicting.withdrawals=[];
  assert.deepEqual(run(fullMode,fullConflicting),run(txMode,txRequest(replacement)));
  const fullTrailing=fullRequest(replacement); fullTrailing.blockRlp+='80';
  refuseFull(fullTrailing,'block-wire-refused','block-wire-rlp:trailing bytes');
  const fullOuter=fullRequest(replacement); fullOuter.blockRlp='80';
  refuseFull(fullOuter,'block-wire-refused','block-wire-rlp:expected list');
  const fullNonminimal=fullRequest(replacement); fullNonminimal.blockRlp='f800';
  refuseFull(fullNonminimal,'block-wire-refused','block-wire-rlp:nonminimal length');
  const blockRows=fullRows(replacement);
  refuseFull(fullRequest(replacement,blockRows.slice(0,3)),'block-wire-refused','block-wire-rlp:arity');
  refuseFull(fullRequest(replacement,[...blockRows,[]]),'block-wire-refused','block-wire-rlp:arity');
  refuseFull(fullRequest(replacement,[blockRows[0],blockRows[1],bytes(''),blockRows[3]]),
    'block-wire-refused','block-wire-rlp:expected list members');
  refuseFull(fullRequest(replacement,[blockRows[0],blockRows[1],[blockRows[0]],blockRows[3]]),
    'block-wire-refused','block-wire-rlp:nonempty ommers');
  refuseFull(fullRequest(replacement,[bytes(txRequest(replacement).childHeaderRlp),blockRows[1],[],blockRows[3]]),
    'block-wire-refused','block-wire-rlp:expected list members');
  const fullHash=fullRequest(replacement); fullHash.blockHash='00'.repeat(32);
  refuseFull(fullHash,'block-hash-refused','hashMismatch');
  assert.equal(fullChecked,3); assert.equal(fullControls,9);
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

  const chain=fixture('chain');
  const twoMode='--two-cancun-blocks';
  const pair={schemaVersion:8,first:fullRequest(chain.first),second:fullRequest(chain.second)};
  const firstStandalone=run(fullMode,pair.first);
  const secondStandalone=run(fullMode,pair.second);
  for(const [result,fixture] of [[firstStandalone,chain.first],[secondStandalone,chain.second]]) {
    assert.equal(result.status,'beacon-prelude-withdrawals-bound-checked');
    for(const [name,index] of fields) assert.equal(hex(bytes(result[name])),fixture.childHeader[index],name);
  }
  const expectedPair={status:'two-block-checked',firstStateRoot:firstStandalone.stateRoot,
    secondStateRoot:secondStandalone.stateRoot,firstReceipts:1,secondReceipts:0};
  assert.deepEqual(run(twoMode,pair),expectedPair);
  const conflictingPair=structuredClone(pair);
  conflictingPair.second.parentHeaderRlp='80';
  conflictingPair.second.expectedParentHash='00'.repeat(32);
  assert.deepEqual(run(twoMode,conflictingPair),expectedPair);
  let pairControls=0;
  function refusePair(r,status,reason) {
    const result=run(twoMode,r);
    assert.equal(result.status,status,JSON.stringify(result));
    assert.equal(result.failure.reason,reason,JSON.stringify(result));
    for(const k of ['firstStateRoot','secondStateRoot','firstReceipts','secondReceipts'])
      assert(!Object.hasOwn(result,k),k);
    pairControls++;
  }
  const missingPair=structuredClone(pair); missingPair.second.accounts=[];
  refusePair(missingPair,'second-refused','beacon-roots-account-unavailable');
  const stalePair=structuredClone(pair);
  stalePair.second.accounts=chain.first.accounts.filter(a=>a.address===addr);
  const staleResult=run(twoMode,stalePair);
  assert.equal(staleResult.status,'second-refused',JSON.stringify(staleResult));
  assert.equal(staleResult.failure.status,'indeterminate',JSON.stringify(staleResult));
  for(const k of ['firstStateRoot','secondStateRoot','firstReceipts','secondReceipts'])
    assert(!Object.hasOwn(staleResult,k),k);
  pairControls++;
  const badFirst=structuredClone(pair); badFirst.first.blockHash='00'.repeat(32);
  badFirst.second.accounts=[];
  refusePair(badFirst,'first-refused','hashMismatch');
  function mutatedSecond(i,v) {
    const changed=structuredClone(chain.second);
    changed.childHeader[i]=v;
    changed.blockHash=hex(keccak(RLP.encode(changed.childHeader.map(bytes))));
    return {...pair,second:fullRequest(changed)};
  }
  refusePair(mutatedSecond(0,'00'.repeat(32)),'second-refused','header-pair-refused');
  refusePair(mutatedSecond(3,'00'.repeat(32)),'second-refused','stateRootMismatch');
  assert.equal(pairControls,5);
  // The earlier execution result has authority over later transport errors.
  let pairTransportControls=0;
  function refusePairTransport(request,stage,reason) {
    const result=run(twoMode,request);
    assert.equal(result.status,stage+'-input-refused',JSON.stringify(result));
    assert.equal(result.failure.status,'indeterminate',JSON.stringify(result));
    assert.equal(typeof result.failure.reason,'string');
    if(reason) assert.equal(result.failure.reason,reason,JSON.stringify(result));
    for(const k of ['firstStateRoot','secondStateRoot','firstReceipts','secondReceipts'])
      assert(!Object.hasOwn(result,k),k);
    pairTransportControls++;
  }
  for(const [mutate,reason] of [
    [q=>{delete q.second.blockRlp;},null],
    [q=>{q.second.transactionFuels=Array.from({length:257},()=> '1');},'transaction-list-resource-limit'],
    [q=>{delete q.second;},null]
  ]) {
    const malformed=structuredClone(pair);
    mutate(malformed);
    refusePairTransport(malformed,'second',reason);
    malformed.first.blockHash='00'.repeat(32);
    refusePair(malformed,'first-refused','hashMismatch');
  }
  const malformedFirst=structuredClone(pair);
  delete malformedFirst.first.blockRlp;
  delete malformedFirst.second;
  refusePairTransport(malformedFirst,'first',null);
  assert.equal(pairTransportControls,4);
  assert.equal(pairControls,8);
  const replayFixture=fixture('replay');
  assert.deepEqual(replayFixture.first,chain.first);
  assert.deepEqual(replayFixture.second,chain.second);
  const third=fullRequest(replayFixture.third);
  const thirdStandalone=run(fullMode,third);
  assert.equal(thirdStandalone.status,'beacon-prelude-withdrawals-bound-checked');
  for(const [name,index] of fields)
    assert.equal(hex(bytes(thirdStandalone[name])),replayFixture.third.childHeader[index],name);
  assert.equal(thirdStandalone.receipts,0);
  const replayMode='--replay-cancun-blocks';
  const requests=[pair.first,pair.second,third];
  const replayRequest=blocks=>({schemaVersion:9,parentHeaderRlp:pair.first.parentHeaderRlp,
    expectedParentHash:pair.first.expectedParentHash,blocks});
  const standalones=[firstStandalone,secondStandalone,thirdStandalone];
  let replayChecked=0,replayControls=0;
  for(let n=1;n<=3;n++) {
    assert.deepEqual(run(replayMode,replayRequest(requests.slice(0,n))),{
      status:'replay-checked',blocks:n,lastBlockHash:requests[n-1].blockHash,
      stateRoot:standalones[n-1].stateRoot});
    replayChecked++;
  }
  const conflictingReplay=structuredClone(requests);
  for(const q of conflictingReplay.slice(1)) {
    q.parentHeaderRlp='80'; q.expectedParentHash='00'.repeat(32);
  }
  assert.deepEqual(run(replayMode,replayRequest(conflictingReplay)),
    run(replayMode,replayRequest(requests)));
  function refuseReplay(blocks,index,reason,status) {
    const result=run(replayMode,replayRequest(blocks));
    assert.equal(result.status,'replay-refused',JSON.stringify(result));
    assert.equal(result.index,index,JSON.stringify(result));
    if(reason) assert.equal(result.failure.reason,reason,JSON.stringify(result));
    if(status) assert.equal(result.failure.status,status,JSON.stringify(result));
    assert(!Object.hasOwn(result,'stateRoot'));
    assert(!Object.hasOwn(result,'lastBlockHash'));
    replayControls++;
  }
  const badThird=structuredClone(requests); badThird[2].accounts=[];
  refuseReplay(badThird,2,'beacon-roots-account-unavailable');
  const staleThird=structuredClone(requests);
  staleThird[2].accounts=chain.first.accounts.filter(a=>a.address===addr);
  refuseReplay(staleThird,2,null,'indeterminate');
  const wrongFirst=structuredClone(badThird); wrongFirst[0].blockHash='00'.repeat(32);
  refuseReplay(wrongFirst,0,'hashMismatch');
  for(const [field,reason] of [[0,'header-pair-refused'],[3,'stateRootMismatch']]) {
    const mutated=structuredClone(replayFixture.third);
    mutated.childHeader[field]='00'.repeat(32);
    mutated.blockHash=hex(keccak(RLP.encode(mutated.childHeader.map(bytes))));
    refuseReplay([pair.first,pair.second,fullRequest(mutated)],2,reason);
  }
  assert.deepEqual(run(replayMode,replayRequest([])),
    {status:'replay-input-refused',reason:'empty-replay'});
  replayControls++;
  assert.deepEqual(run(replayMode,replayRequest(Array.from({length:17},()=>({})))),
    {status:'indeterminate',reason:'replay-resource-limit'});
  replayControls++;
  assert.equal(replayChecked,3); assert.equal(replayControls,7);
  // All three blocks change the state, including the transaction-free successors.
  const stateful=fixture('stateful');
  assert.equal(stateful.length,3);
  assert.deepEqual(stateful.map(b=>b.transactions.length),[1,0,0]);
  assert.deepEqual(stateful.map(b=>b.withdrawals.length),[4,1,0]);
  assert.equal(new Set(stateful.map(b=>b.childHeader[3])).size,3);
  const statefulRequests=stateful.map(b=>fullRequest(b));
  const statefulRequest=blocks=>({schemaVersion:9,parentHeaderRlp:statefulRequests[0].parentHeaderRlp,
    expectedParentHash:statefulRequests[0].expectedParentHash,blocks});
  let statefulStandalone=0,statefulReplay=0,statefulControls=0;
  for(let i=0;i<stateful.length;i++) {
    const expected=stateful[i];
    const actual=run(fullMode,statefulRequests[i]);
    assert.equal(actual.status,'beacon-prelude-withdrawals-bound-checked',JSON.stringify(actual));
    for(const [name,index] of fields) assert.equal(hex(bytes(actual[name])),expected.childHeader[index],name);
    assert.equal(actual.receipts,expected.transactions.length);
    statefulStandalone++;
    assert.deepEqual(run(replayMode,statefulRequest(statefulRequests.slice(0,i+1))),{
      status:'replay-checked',blocks:i+1,lastBlockHash:expected.blockHash,stateRoot:expected.childHeader[3]});
    statefulReplay++;
  }
  function refuseStateful(blocks,index,status,reason) {
    const result=run(replayMode,statefulRequest(blocks));
    assert.equal(result.status,'replay-refused',JSON.stringify(result));
    assert.equal(result.index,index,JSON.stringify(result));
    assert.equal(result.failure.status,status,JSON.stringify(result));
    if(reason) assert.equal(result.failure.reason,reason,JSON.stringify(result));
    assert(!Object.hasOwn(result,'stateRoot'));
    assert(!Object.hasOwn(result,'lastBlockHash'));
    statefulControls++;
  }
  const statefulStale=structuredClone(statefulRequests);
  statefulStale[1].accounts=statefulRequests[0].accounts;
  refuseStateful(statefulStale,1,'indeterminate');
  const missingStatefulSlot=structuredClone(statefulRequests);
  const slotIndex=(BigInt('0x'+stateful[1].childHeader[11])%8191n).toString();
  const systemAccount=missingStatefulSlot[1].accounts.find(a=>a.address===addr);
  assert(systemAccount.storage.some(s=>s.key===slotIndex));
  systemAccount.storage=systemAccount.storage.filter(s=>s.key!==slotIndex);
  refuseStateful(missingStatefulSlot,1,'indeterminate','beacon-roots-storage-unavailable');
  const wrongWithdrawal=structuredClone(stateful[1]);
  wrongWithdrawal.withdrawals[0].amount='5';
  refuseStateful([statefulRequests[0],fullRequest(wrongWithdrawal)],1,'withdrawal-refused','withdrawalRootMismatch');
  const skippedPrelude=structuredClone(stateful[2]);
  skippedPrelude.childHeader[3]=skippedPrelude.parentHeader[3];
  skippedPrelude.blockHash=hex(keccak(RLP.encode(skippedPrelude.childHeader.map(bytes))));
  refuseStateful([statefulRequests[0],statefulRequests[1],fullRequest(skippedPrelude)],2,
    'commitment-refused','stateRootMismatch');
  assert.equal(statefulStandalone,3); assert.equal(statefulReplay,3); assert.equal(statefulControls,4);
  // Execution-layer timestamp gap: the same EIP-4788 slot pair is reused.
  // No claim that these synthetic blocks have consensus-layer authentication.
  const wrap=fixture('wrap');
  assert.equal(wrap.length,3);
  assert.deepEqual(wrap[0],stateful[0]);
  const t0=BigInt('0x'+wrap[0].childHeader[11]);
  const t1=BigInt('0x'+wrap[1].childHeader[11]);
  const t2=BigInt('0x'+wrap[2].childHeader[11]);
  assert.equal(t1-t0,12n*8191n);
  assert.equal(t2-t1,12n);
  const wrapIndex=t0%8191n;
  assert.equal(t1%8191n,wrapIndex);
  assert.equal(wrap[1].childHeader[19],'00'.repeat(32));
  assert.equal(new Set(wrap.map(b=>b.childHeader[3])).size,3);
  async function wrapSlot(block,key) {
    const account=block.accounts.find(a=>a.address===addr);
    assert(account);
    const leaf=await verifyProofBag(fixed(addr,20),account.accountProof.map(bytes),
      {root:bytes(block.parentHeader[3]),useKeyHashing:true});
    assert(leaf!==null);
    const fields=RLP.decode(leaf);
    const slot=account.storage.find(s=>s.key===String(key));
    assert(slot);
    const value=await verifyProofBag(fixed(key,32),slot.proof.map(bytes),
      {root:fields[2],useKeyHashing:true});
    return value===null?null:bytesToBigInt(RLP.decode(value));
  }
  assert.equal(await wrapSlot(wrap[1],wrapIndex),t0);
  assert.equal(await wrapSlot(wrap[1],wrapIndex+8191n),BigInt('0x'+wrap[0].childHeader[19]));
  assert.equal(await wrapSlot(wrap[2],wrapIndex),t1);
  assert.equal(await wrapSlot(wrap[2],wrapIndex+8191n),null);
  assert.equal(await wrapSlot(wrap[2],20000n),42n);
  const wrapRequests=wrap.map(b=>fullRequest(b));
  let wrapStandalone=0,wrapReplay=0,wrapControls=0;
  for(let i=0;i<wrap.length;i++) {
    const expected=wrap[i];
    const actual=run(fullMode,wrapRequests[i]);
    assert.equal(actual.status,'beacon-prelude-withdrawals-bound-checked',JSON.stringify(actual));
    for(const [name,index] of fields) assert.equal(hex(bytes(actual[name])),expected.childHeader[index],name);
    assert.equal(actual.receipts,expected.transactions.length);
    wrapStandalone++;
    assert.deepEqual(run(replayMode,statefulRequest(wrapRequests.slice(0,i+1))),{
      status:'replay-checked',blocks:i+1,lastBlockHash:expected.blockHash,stateRoot:expected.childHeader[3]});
    wrapReplay++;
  }
  function refuseWrap(blocks,index,status,reason) {
    const result=run(replayMode,statefulRequest(blocks));
    assert.equal(result.status,'replay-refused',JSON.stringify(result));
    assert.equal(result.index,index,JSON.stringify(result));
    assert.equal(result.failure.status,status,JSON.stringify(result));
    if(reason) assert.equal(result.failure.reason,reason,JSON.stringify(result));
    assert(!Object.hasOwn(result,'stateRoot'));
    assert(!Object.hasOwn(result,'lastBlockHash'));
    wrapControls++;
  }
  const oldWrapProof=structuredClone(wrapRequests);
  oldWrapProof[2].accounts=wrapRequests[1].accounts;
  refuseWrap(oldWrapProof,2,'indeterminate');
  const wrongWrapRoot=structuredClone(wrap[1]);
  wrongWrapRoot.childHeader[3]=wrap[0].childHeader[3];
  wrongWrapRoot.blockHash=hex(keccak(RLP.encode(wrongWrapRoot.childHeader.map(bytes))));
  refuseWrap([wrapRequests[0],fullRequest(wrongWrapRoot)],1,'commitment-refused','stateRootMismatch');
  assert.equal(wrapStandalone,3); assert.equal(wrapReplay,3); assert.equal(wrapControls,2);
  // Exercise the actual local 16-block acceptance boundary, with deletion
  // followed by reinsertion at the same ring index before further updates.
  const bounded=fixture('bounded');
  assert.equal(bounded.length,16);
  assert.deepEqual(bounded.slice(0,2),wrap.slice(0,2));
  assert.equal(new Set(bounded.map(b=>b.childHeader[3])).size,16);
  assert.equal(bounded[15].childHeader[3],'84adb3d7d8f87d69c397bb48c5f27bab9568795f9318fb369d28aa13d9506ec3');
  assert.equal(bounded[15].blockHash,'f8b1bdf6c1402f4a2198551ffb68e0b697b3bedb308fc13226280f01ccd3ba8f');
  assert.equal(BigInt('0x'+bounded[2].childHeader[11])-t1,12n*8191n);
  assert.equal(await wrapSlot(bounded[2],wrapIndex+8191n),null);
  assert.equal(await wrapSlot(bounded[3],wrapIndex+8191n),BigInt('0x'+bounded[2].childHeader[19]));
  assert.equal(await wrapSlot(bounded[15],20000n),42n);
  const boundedRequests=bounded.map(b=>fullRequest(b));
  let boundedStandalone=0,boundedReplay=0,boundedControls=0;
  for(let i=0;i<bounded.length;i++) {
    if(i>0) {
      assert.equal(bounded[i].expectedParentHash,bounded[i-1].blockHash);
      assert.deepEqual(bounded[i].parentHeader,bounded[i-1].childHeader);
    }
    const actual=run(fullMode,boundedRequests[i]);
    assert.equal(actual.status,'beacon-prelude-withdrawals-bound-checked',JSON.stringify(actual));
    for(const [name,index] of fields) assert.equal(hex(bytes(actual[name])),bounded[i].childHeader[index],name);
    assert.equal(actual.receipts,bounded[i].transactions.length);
    boundedStandalone++;
  }
  function checkReplayContinuity(assert, runReplay, rows, expected) {
    assert.equal(rows.length,16);
    assert.equal(expected.length,16);
    const copy=()=>JSON.parse(JSON.stringify(rows));
    const verdict=n=>({status:'replay-checked',blocks:n,
      lastBlockHash:expected[n-1].blockHash,stateRoot:expected[n-1].childHeader[3]});
    let prefixes=0,staleWitnesses=0,conflictingParents=0;
    for(let n=1;n<=rows.length;n++) {
      assert.deepEqual(runReplay(rows.slice(0,n)),verdict(n));
      prefixes++;
    }
    for(let i=1;i<rows.length;i++) {
      assert.notEqual(expected[i].parentHeader[3],expected[i-1].parentHeader[3]);
      const stale=copy();
      stale[i].accounts=stale[i-1].accounts;
      const result=runReplay(stale);
      assert.deepEqual(Object.keys(result).sort(),['failure','index','status']);
      assert.equal(result.status,'replay-refused',JSON.stringify(result));
      assert.equal(result.index,i,JSON.stringify(result));
      assert.equal(result.failure.status,'indeterminate',JSON.stringify(result));
      staleWitnesses++;
    }
    const conflicting=copy();
    for(const row of conflicting.slice(1)) {
      row.parentHeaderRlp='80';
      row.expectedParentHash='00'.repeat(32);
    }
    assert.deepEqual(runReplay(conflicting),verdict(rows.length));
    conflictingParents++;
    return {prefixes,staleWitnesses,conflictingParents};
  }
  const replayContinuity=checkReplayContinuity(assert,xs=>run(replayMode,statefulRequest(xs)),boundedRequests,bounded);
  boundedReplay=replayContinuity.prefixes;
  assert.deepEqual(replayContinuity,{prefixes:16,staleWitnesses:15,conflictingParents:1});
  // A valid witness and rehashed serialized header must not hide a broken link.
  function checkReplayParentLinks(assert, runReplay, rows, mutateParent) {
    let wrongLinks=0, earlierLinkWins=0;
    for(let i=0;i<rows.length;i++) {
      const changed=rows.slice();
      changed[i]=mutateParent(i);
      function check(xs) {
        const result=runReplay(xs);
        assert.deepEqual(Object.keys(result).sort(),['failure','index','status']);
        assert.equal(result.status,'replay-refused');
        assert.equal(result.index,i);
        assert.equal(result.failure.status,'indeterminate');
        assert.equal(result.failure.reason,'header-pair-refused');
      }
      check(changed);
      wrongLinks++;
      if(i+1<rows.length) {
        const later=changed.slice();
        later[i+1]={...later[i+1]};
        delete later[i+1].blockRlp;
        check(later);
        earlierLinkWins++;
      }
    }
    return {wrongLinks,earlierLinkWins};
  }
  const replayParentLinks=checkReplayParentLinks(assert,xs=>run(replayMode,statefulRequest(xs)),boundedRequests,i=>{
    const changed=structuredClone(bounded[i]);
    const wrongParent='00'.repeat(32);
    assert.notEqual(changed.childHeader[0],wrongParent);
    changed.childHeader[0]=wrongParent;
    changed.blockHash=hex(keccak(RLP.encode(changed.childHeader.map(bytes))));
    assert.notEqual(changed.blockHash,bounded[i].blockHash);
    return fullRequest(changed);
  });
  assert.deepEqual(replayParentLinks,{wrongLinks:16,earlierLinkWins:15});
  // Rehash each modified header so a failed commitment cannot be masked by hash admission.
  function checkReplayCommitments(assert, runReplay, rows, mutateCommitment) {
    assert.equal(rows.length,16);
    let stateRoots=0,withdrawalRoots=0;
    for(let i=0;i<rows.length;i++) {
      for(const [field,status,reason] of [
        [3,'commitment-refused','stateRootMismatch'],
        [16,'withdrawal-refused','withdrawalRootMismatch']
      ]) {
        const changed=rows.slice();
        changed[i]=mutateCommitment(i,field);
        const result=runReplay(changed);
        assert.deepEqual(result,{status:'replay-refused',index:i,failure:{status,reason}});
        if(field===3) stateRoots++; else withdrawalRoots++;
      }
    }
    return {stateRoots,withdrawalRoots};
  }
  const replayCommitments=checkReplayCommitments(assert,xs=>run(replayMode,statefulRequest(xs)),boundedRequests,(i,field)=>{
    const changed=structuredClone(bounded[i]);
    const original=changed.childHeader[field];
    assert.equal(original.length,64);
    changed.childHeader[field]=(parseInt(original.slice(0,2),16)^1).toString(16).padStart(2,'0')+original.slice(2);
    assert.notEqual(changed.childHeader[field],original);
    changed.blockHash=hex(keccak(RLP.encode(changed.childHeader.map(bytes))));
    assert.notEqual(changed.blockHash,bounded[i].blockHash);
    return fullRequest(changed);
  });
  assert.deepEqual(replayCommitments,{stateRoots:16,withdrawalRoots:16});
  const boundedBad=structuredClone(boundedRequests);
  boundedBad[15].blockHash='00'.repeat(32);
  const boundedFailure=run(replayMode,statefulRequest(boundedBad));
  assert.equal(boundedFailure.status,'replay-refused');
  assert.equal(boundedFailure.index,15);
  assert.equal(boundedFailure.failure.reason,'hashMismatch');
  assert(!Object.hasOwn(boundedFailure,'stateRoot'));
  assert(!Object.hasOwn(boundedFailure,'lastBlockHash'));
  boundedControls++;
  assert.deepEqual(run(replayMode,statefulRequest([...boundedRequests,{}])),
    {status:'indeterminate',reason:'replay-resource-limit'});
  boundedControls++;
  assert.equal(boundedStandalone,16); assert.equal(boundedReplay,16); assert.equal(boundedControls,2);
  // Test the first-refusal contract at every supported row index.
  function checkReplayRefusalMatrix(assert, runReplay, rows) {
    assert.equal(rows.length,16);
    const copy=()=>JSON.parse(JSON.stringify(rows));
    const hashFault=(xs,i)=>{xs[i].blockHash='01';};
    const transportFault=(xs,i)=>{delete xs[i].blockRlp;};
    let checked=0;
    function check(xs,index,kind) {
      const actual=runReplay(xs);
      assert.deepEqual(Object.keys(actual).sort(),['failure','index','status']);
      assert.equal(actual.index,index);
      if(kind==='execution') {
        assert.equal(actual.status,'replay-refused');
        assert.deepEqual(actual.failure,{status:'block-hash-refused',reason:'hashWidth'});
      } else {
        assert.equal(actual.status,'replay-input-refused');
        assert.deepEqual(Object.keys(actual.failure).sort(),['reason','status']);
        assert.equal(actual.failure.status,'indeterminate');
        assert.equal(typeof actual.failure.reason,'string');
        assert(actual.failure.reason.length>0);
      }
      checked++;
    }
    for(let i=0;i<rows.length;i++) {
      const execution=copy(); hashFault(execution,i); check(execution,i,'execution');
      const transport=copy(); transportFault(transport,i); check(transport,i,'transport');
    }
    for(const [i,j] of [[0,15],[7,8],[14,15]]) {
      const executionFirst=copy(); hashFault(executionFirst,i); transportFault(executionFirst,j);
      check(executionFirst,i,'execution');
      const transportFirst=copy(); transportFault(transportFirst,i); hashFault(transportFirst,j);
      check(transportFirst,i,'transport');
    }
    const tooLong=copy(); hashFault(tooLong,0); transportFault(tooLong,1); tooLong.push({});
    assert.deepEqual(runReplay(tooLong),{status:'indeterminate',reason:'replay-resource-limit'});
    return checked+1;
  }
  const replayRefusalMatrix=checkReplayRefusalMatrix(assert,xs=>run(replayMode,statefulRequest(xs)),boundedRequests);
  assert.equal(replayRefusalMatrix,39);
  // Row transport errors must not hide an earlier checked execution refusal.
  let transportControls=0;
  function refuseTransport(blocks,index,reason) {
    const result=run(replayMode,statefulRequest(blocks));
    assert.equal(result.status,'replay-input-refused',JSON.stringify(result));
    assert.equal(result.index,index,JSON.stringify(result));
    assert.equal(result.failure.status,'indeterminate',JSON.stringify(result));
    assert.equal(typeof result.failure.reason,'string');
    if(reason) assert.equal(result.failure.reason,reason,JSON.stringify(result));
    assert(!Object.hasOwn(result,'stateRoot'));
    assert(!Object.hasOwn(result,'lastBlockHash'));
    transportControls++;
  }
  const malformedRow=structuredClone(statefulRequests[1]);
  delete malformedRow.blockRlp;
  const overBudgetRow=structuredClone(statefulRequests[1]);
  overBudgetRow.transactionFuels=Array.from({length:257},()=> '1');
  const badPrefix=structuredClone(statefulRequests[0]);
  badPrefix.blockHash='00'.repeat(32);
  refuseTransport([statefulRequests[0],malformedRow],1);
  refuseTransport([malformedRow,badPrefix],0);
  refuseTransport([statefulRequests[0],overBudgetRow],1,'transaction-list-resource-limit');
  const earlier=run(replayMode,statefulRequest([badPrefix]));
  assert.equal(earlier.status,'replay-refused');
  assert.equal(earlier.index,0);
  assert.equal(earlier.failure.reason,'hashMismatch');
  for(const row of [malformedRow,overBudgetRow]) {
    const result=run(replayMode,statefulRequest([badPrefix,row]));
    assert.deepEqual(result,earlier);
    assert(!Object.hasOwn(result,'stateRoot'));
    assert(!Object.hasOwn(result,'lastBlockHash'));
    transportControls++;
  }
  assert.equal(transportControls,5);
  // A second signed transaction uses the sender's authenticated updated nonce.
  const signedChain=fixture('signed');
  assert.deepEqual(signedChain.first,replacement);
  const signer='7e5f4552091a69125d5dfcb7b8c2659029395bdf';
  const signerNumber=BigInt('0x'+signer).toString();
  const signedSecond=signedChain.second;
  assert.equal(signedSecond.parentHeader[3],signedChain.first.childHeader[3]);
  assert.equal(signedSecond.expectedParentHash,signedChain.first.blockHash);
  const senderWitness=signedSecond.accounts.find(a=>a.address===signerNumber);
  assert(senderWitness);
  const senderLeaf=await verifyProofBag(bytes(signer),senderWitness.accountProof.map(bytes),
    {root:bytes(signedSecond.parentHeader[3]),useKeyHashing:true});
  assert(senderLeaf);
  assert.equal(bytesToBigInt(RLP.decode(senderLeaf)[0]),8n);
  let signedSuccessorSignatures=0;
  for(const [raw,nonce] of [[signedSecond.transactions[0].rawHex,8n],[signedChain.wrongNonceRaw,7n]]) {
    const fields=RLP.decode(bytes(raw));
    assert.equal(fields.length,9);
    assert.equal(hex(RLP.encode(fields)),raw);
    assert.equal(bytesToBigInt(fields[0]),nonce);
    assert.equal(bytesToBigInt(fields[1]),5n);
    assert.equal(bytesToBigInt(fields[2]),21000n);
    assert.equal(hex(fields[3]),'2b5ad5c4795c026514f8317c7a215e218dccd6cf');
    assert.equal(bytesToBigInt(fields[4]),17n);
    assert.equal(fields[5].length,0);
    const v=bytesToBigInt(fields[6]);
    assert(v===37n||v===38n);
    const signing=keccak(RLP.encode([...fields.slice(0,6),nat(1),nat(0),nat(0)]));
    assert.equal(hex(publicToAddress(ecrecover(signing,v-10n,
      fixed(bytesToBigInt(fields[7]),32),fixed(bytesToBigInt(fields[8]),32)))),signer);
    signedSuccessorSignatures++;
  }
  const signedRequests=[signedChain.first,signedSecond].map(q=>fullRequest(q));
  const signedRequest=blocks=>({schemaVersion:9,parentHeaderRlp:signedRequests[0].parentHeaderRlp,
    expectedParentHash:signedRequests[0].expectedParentHash,blocks});
  let signedSuccessorStandalone=0,signedSuccessorReplay=0,signedSuccessorControls=0;
  for(let i=0;i<2;i++) {
    const expected=i===0?signedChain.first:signedSecond;
    const actual=run(fullMode,signedRequests[i]);
    assert.equal(actual.status,'beacon-prelude-withdrawals-bound-checked',JSON.stringify(actual));
    assert.equal(actual.receipts,1);
    for(const [name,index] of fields)
      assert.equal(hex(bytes(actual[name])),expected.childHeader[index],name);
    signedSuccessorStandalone++;
    assert.deepEqual(run(replayMode,signedRequest(signedRequests.slice(0,i+1))),{
      status:'replay-checked',blocks:i+1,lastBlockHash:expected.blockHash,stateRoot:expected.childHeader[3]});
    signedSuccessorReplay++;
  }
  function refuseSignedSuccessor(second,status,reason) {
    const result=run(replayMode,signedRequest([signedRequests[0],second]));
    assert.equal(result.status,'replay-refused',JSON.stringify(result));
    assert.equal(result.index,1,JSON.stringify(result));
    assert.equal(result.failure.status,status,JSON.stringify(result));
    if(reason) {
      assert.equal(result.failure.reason,reason,JSON.stringify(result));
      assert.equal(result.failure.index,0,JSON.stringify(result));
    }
    assert(!Object.hasOwn(result,'stateRoot'));
    assert(!Object.hasOwn(result,'lastBlockHash'));
    signedSuccessorControls++;
  }
  const wrongNonce=structuredClone(signedSecond);
  wrongNonce.transactions[0].rawHex=signedChain.wrongNonceRaw;
  const wrongTrie=new MerklePatriciaTrie({useKeyHashing:false});
  await wrongTrie.put(RLP.encode(nat(0)),bytes(signedChain.wrongNonceRaw));
  wrongNonce.childHeader[4]=hex(wrongTrie.root());
  wrongNonce.blockHash=hex(keccak(RLP.encode(wrongNonce.childHeader.map(bytes))));
  refuseSignedSuccessor(fullRequest(wrongNonce),'rejected','invalid-sender-nonce');
  const staleSender=structuredClone(signedRequests[1]);
  staleSender.accounts.find(a=>a.address===signerNumber).accountProof=
    signedChain.first.accounts.find(a=>a.address===signerNumber).accountProof;
  refuseSignedSuccessor(staleSender,'indeterminate');
  assert.equal(signedSuccessorSignatures,2);
  assert.equal(signedSuccessorStandalone,2);
  assert.equal(signedSuccessorReplay,2);
  assert.equal(signedSuccessorControls,2);
  // Both rows execute a real signed transaction; the mutated header must not
  // obscure the admitted bytes or the earlier row's refusal.
  function checkSignedReplayCommitments(assert, runReplay, rows, mutate) {
    assert.equal(rows.length,2);
    const cases=[
      [16,'withdrawal-refused','withdrawalRootMismatch'],
      [3,'commitment-refused','stateRootMismatch'],
      [4,'commitment-refused','transactionRootMismatch'],
      [5,'commitment-refused','receiptRootMismatch'],
      [6,'commitment-refused','logsBloomMismatch']
    ];
    let single=0,sameRow=0,acrossRows=0;
    function check(changed,index,field) {
      const [,status,reason]=cases.find(x=>x[0]===field);
      const actual=runReplay(changed);
      assert.deepEqual(Object.keys(actual).sort(),['failure','index','status']);
      assert.equal(actual.status,'replay-refused');
      assert.equal(actual.index,index);
      assert.deepEqual(Object.keys(actual.failure).sort(),['reason','status']);
      assert.equal(actual.failure.status,status);
      const qualified=[4,5,6].includes(field) &&
        actual.failure.reason==='EVMCleanroom.OrderedCommitments.Error.'+reason;
      assert(qualified || actual.failure.reason===reason);
    }
    for(let i=0;i<rows.length;i++) {
      for(const [field] of cases) {
        const changed=rows.slice();
        changed[i]=mutate(i,[field]);
        check(changed,i,field);
        single++;
      }
      for(const [first,second] of [[4,5],[5,6]]) {
        const changed=rows.slice();
        changed[i]=mutate(i,[first,second]);
        check(changed,i,first);
        sameRow++;
      }
    }
    for(const [first,second] of [[5,4],[6,16]]) {
      check([mutate(0,[first]),mutate(1,[second])],0,first);
      acrossRows++;
    }
    return {single,sameRow,acrossRows};
  }
  const signedReplayCommitments=checkSignedReplayCommitments(assert,
    xs=>run(replayMode,signedRequest(xs)),signedRequests,(i,indices)=>{
      const original=i===0?signedChain.first:signedSecond;
      const changed=structuredClone(original);
      for(const field of indices) {
        const value=changed.childHeader[field];
        assert.equal(value.length,field===6?512:64);
        changed.childHeader[field]=(parseInt(value.slice(0,2),16)^1).toString(16).padStart(2,'0')+value.slice(2);
        assert.notEqual(changed.childHeader[field],value);
      }
      changed.blockHash=hex(keccak(RLP.encode(changed.childHeader.map(bytes))));
      assert.notEqual(changed.blockHash,original.blockHash);
      const request=fullRequest(changed);
      assert.deepEqual(fullRows(changed).slice(1),fullRows(original).slice(1));
      assert.deepEqual(request.accounts,signedRequests[i].accounts);
      assert.deepEqual(request.transactionFuels,signedRequests[i].transactionFuels);
      return request;
    });
  assert.deepEqual(signedReplayCommitments,{single:10,sameRow:4,acrossRows:2});
  // Independently specify the complete refusal, not just parity.
  const missingRootFailure={status:'indeterminate',index:null,
    reason:'state-witness: trie-proof: missing-referenced-node'};
  const wrongNonceFailure={status:'rejected',index:0,reason:'invalid-sender-nonce'};
  function requireMissingRoot(assert, hashNode, emptyRoot, root, good, bad) {
    assert.notEqual(root,emptyRoot);
    assert.equal(good.address,bad.address);
    assert(good.accountProof.some(node=>hashNode(node)===root));
    assert(!bad.accountProof.some(node=>hashNode(node)===root));
  }
  // A whole stale account list can have different addresses and order.
  function requireStaleRoot(assert, hashNode, emptyRoot, root, good, stale) {
    assert.notEqual(root,emptyRoot);
    assert(good.length>0 && stale.length>0);
    assert(good.every(a=>a.accountProof.some(node=>hashNode(node)===root)));
    assert(stale.every(a=>!a.accountProof.some(node=>hashNode(node)===root)));
  }
  function withoutRoot(assert, hashNode, emptyRoot, root, row, address) {
    const out=structuredClone(row);
    const good=row.accounts.find(a=>a.address===address);
    const bad=out.accounts.find(a=>a.address===address);
    assert(good&&bad);
    bad.accountProof=bad.accountProof.filter(node=>hashNode(node)!==root);
    requireMissingRoot(assert,hashNode,emptyRoot,root,good,bad);
    return out;
  }
  function checkStateChangingSplit(assert, runReplay, hashHeader, report, label, rows, expected, n, mutations) {
    assert.equal(rows.length,expected.length);
    assert(n>0 && n<rows.length);
    const prefix=expected[n-1], last=expected[expected.length-1];
    assert.equal(expected[n].expectedParentHash,prefix.blockHash);
    assert.deepEqual(expected[n].parentHeader,prefix.childHeader);
    assert.notEqual(expected[n].parentHeader[3],expected[n-1].parentHeader[3]);
    assert.equal(hashHeader(rows[n].parentHeaderRlp),prefix.blockHash);
    const request=(start,blocks)=>({schemaVersion:9,
      parentHeaderRlp:rows[start].parentHeaderRlp,
      expectedParentHash:rows[start].expectedParentHash,blocks});
    const verdict=(end,count)=>({status:'replay-checked',blocks:count,
      lastBlockHash:end.blockHash,stateRoot:end.childHeader[3]});
    function compare(id,req,wanted) {
      const actual=runReplay(req);
      assert.deepEqual(actual,wanted,id);
      report({case:label+'-'+id,actual});
    }
    compare('prefix',request(0,rows.slice(0,n)),verdict(prefix,n));
    compare('suffix',request(n,rows.slice(n)),verdict(last,rows.length-n));
    let refusals=0;
    for(const {id,row,failure} of mutations) {
      assert.notDeepEqual(row,rows[n]);
      const bad=rows.slice(); bad[n]=row;
      const wanted=index=>({status:'replay-refused',index,failure});
      compare(id+'-full',request(0,bad),wanted(n));
      compare(id+'-suffix',request(n,bad.slice(n)),wanted(0));
      refusals+=2;
    }
    return {checked:2,refusals};
  }
  let stateChangingSplitChecked=0,stateChangingSplitRefusals=0;
  const hashReplayHeader=wire=>hex(keccak(bytes(wire)));
  const emptyReplayRoot=hashReplayHeader('80');
  const runSplitReplay=request=>run(replayMode,request);
  const reportSplit=record=>console.log(JSON.stringify({stateChangingSplitCase:record}));
  function addStateChangingSplit(label,rows,expected,n,mutations) {
    const result=checkStateChangingSplit(assert,runSplitReplay,hashReplayHeader,reportSplit,label,rows,expected,n,mutations);
    stateChangingSplitChecked+=result.checked;
    stateChangingSplitRefusals+=result.refusals;
  }
  for(let n=1;n<wrapRequests.length;n++) {
    const current=wrapRequests[n],root=wrap[n].parentHeader[3];
    const stale={...current,accounts:wrapRequests[n-1].accounts};
    requireStaleRoot(assert,hashReplayHeader,emptyReplayRoot,root,current.accounts,stale.accounts);
    addStateChangingSplit('wrap-'+n,wrapRequests,wrap,n,[
      {id:'stale',row:stale,failure:missingRootFailure},
      {id:'missing-root',row:withoutRoot(assert,hashReplayHeader,emptyReplayRoot,root,current,current.accounts[0].address),failure:missingRootFailure}]);
  }
  const signedRoot=signedSecond.parentHeader[3];
  requireMissingRoot(assert,hashReplayHeader,emptyReplayRoot,signedRoot,
    signedRequests[1].accounts.find(a=>a.address===signerNumber),
    staleSender.accounts.find(a=>a.address===signerNumber));
  const wrongNonceRequest=fullRequest(wrongNonce);
  addStateChangingSplit('signed-1',signedRequests,[signedChain.first,signedSecond],1,[
    {id:'stale',row:staleSender,failure:missingRootFailure},
    {id:'wrong-nonce',row:wrongNonceRequest,failure:wrongNonceFailure},
    {id:'missing-root',row:withoutRoot(assert,hashReplayHeader,emptyReplayRoot,signedRoot,signedRequests[1],signerNumber),failure:missingRootFailure},
    {id:'missing-root-wrong-nonce',row:withoutRoot(assert,hashReplayHeader,emptyReplayRoot,signedRoot,wrongNonceRequest,signerNumber),failure:missingRootFailure}]);
  assert.equal(stateChangingSplitChecked,6);
  assert.equal(stateChangingSplitRefusals,16);
  assert.equal(controls,5);
  console.log(JSON.stringify({checked:3,controls,rawChecked,rawControls,rawConflictingFieldsIgnored:1,bodyChecked,bodyControls,bodyConflictingFieldsIgnored:1,txChecked,txControls,txExtracted,txConflictingFieldsIgnored:1,fullChecked,fullControls,fullConflictingFieldsIgnored:1,twoBlockChecked:1,twoBlockControls:pairControls,twoBlockTransportControls:pairTransportControls,twoBlockConflictingFieldsIgnored:1,replayChecked,replayControls,replayConflictingFieldsIgnored:1,statefulStandalone,statefulReplay,statefulControls,wrapStandalone,wrapReplay,wrapControls,boundedStandalone,boundedReplay,boundedControls,replayContinuity,replayParentLinks,replayCommitments,replayRefusalMatrix,transportControls,signedSuccessorSignatures,signedSuccessorStandalone,signedSuccessorReplay,signedSuccessorControls,signedReplayCommitments,stateChangingSplitChecked,stateChangingSplitRefusals,fixtures}));
} finally {rmSync(dir,{recursive:true,force:true});}
