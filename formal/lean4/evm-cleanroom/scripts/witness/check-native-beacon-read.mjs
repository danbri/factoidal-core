/** Test only: retained signed bytes, independent Cancun frame and commitments.
 * No client imports or new packages. A LOG0 makes the actual getter output
 * observable in the receipt root (not just the final beacon account state).
 */
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createRequire} from 'node:module';
import {writeFileSync,mkdtempSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {bytes,hex,nat,fixed,keccak,RLP,MerklePatriciaTrie,buildStateWitness,
  checkStateWitness,digest,checkSources} from './oracle.mjs';
const require=createRequire(new URL('../differential/package.json',import.meta.url));
const {Common,Mainnet,Hardfork}=require('@ethereumjs/common');
const {createEVM}=require('@ethereumjs/evm');
const {Account,createAddressFromString,bigIntToUnpaddedBytes}=require('@ethereumjs/util');
const binary=process.argv[2]; assert(binary); checkSources();
const source=fileURLToPath(new URL('./signed-withdrawal-request.py',import.meta.url));
const oracle=fileURLToPath(new URL('./keccak-stdin.mjs',import.meta.url));
const generated=spawnSync('python3',[source],{env:{...process.env,ETHEREUM_TEST_KECCAK_NODE:oracle},
  encoding:'utf8',timeout:180000,maxBuffer:1048576});
assert.equal(generated.status,0,generated.stderr||String(generated.error));
const template=JSON.parse(generated.stdout);
assert.equal(template.transactions.length,1);
const timestamp=BigInt('0x'+template.childHeader[11]);
const index=timestamp%8191n, rootIndex=index+8191n;
const beacon=BigInt('0x000f3df6d732807ef1319fb7b8bb8522d0beac02');
const sender=BigInt('0x7e5f4552091a69125d5dfcb7b8c2659029395bdf');
const other=BigInt('0x2b5ad5c4795c026514f8317c7a215e218dccd6cf');
const recipient=193n, coinbase=196n;
const canonical='3373fffffffffffffffffffffffffffffffffffffffe14604d57602036146024575f5ffd5b5f35801560495762001fff810690815414603c575f5ffd5b62001fff01545f5260205ff35b5f5ffd5b62001fff42064281555f359062001fff015500';
assert.equal(bytes(canonical).length,97);
assert(timestamp>8191n && timestamp<2n**32n);
// MSTORE timestamp at 0; STATICCALL with input [0,32), output [32,64).
// MSTORE success at 0; LOG0 [0,64); STOP. On revert the zeroed output
// window stays zero, so neither the old root nor the timestamp can fake success.
const wrapper='63'+hex(fixed(timestamp,4))+'5f526020602060205f73'+hex(fixed(beacon,20))+'617530fa5f5260405fa000';
const oldCode='5f49805f555f52610abc60205fa160205ff3';
const oldSlots=[[0,7],[1,9],[2,0],[3,0]];
const record=(address,nonce,balance,codeHex,slots=[],exists=true)=>({
  address:String(address),nonce:String(nonce),balance:String(balance),codeHex,exists,
  storage:slots.map(([key,value])=>({key:String(key),value:String(value)}))
});
const parent=[
  record(sender,7,10n**15n,''),record(other,9,10n**15n,''),
  record(recipient,1,5000,wrapper,oldSlots),record(194,1,100,'',oldSlots),
  record(197,1,100,oldCode.slice(0,-2)+'fd',oldSlots),
  record(198,1,100,oldCode.slice(0,-2)+'fe',oldSlots),
  record(199,1,100,'5f4000',oldSlots),record(coinbase,1,11,''),
  record(0,0,0,'',[],false),
  record(beacon,1,13,canonical,[[index,timestamp-8191n],[rootIndex,99n],[20000,42]])
];
const addr=n=>createAddressFromString('0x'+hex(fixed(n,20)));
function get(rows,n){const row=rows.find(x=>x.address===String(n)); assert(row); return row;}
function putSlot(rows,key,value){
  const slot=get(rows,beacon).storage.find(x=>x.key===String(key)); assert(slot);
  slot.value=String(value);
}
function credit(rows,who,amount) {
  const row=get(rows,who);
  if(amount!==0n) row.exists=true;
  row.balance=String(BigInt(row.balance)+amount);
}
const admitted=await buildStateWitness(parent);
await checkStateWitness(admitted,parent);
const raw=bytes(template.transactions[0].rawHex);
assert.equal(raw[0],3);
const txFields=RLP.decode(raw.subarray(1));
const number=x=>x.length?BigInt('0x'+hex(x)):0n;
assert.equal(number(txFields[1]),7n);
assert.equal(number(txFields[2]),3n);
assert.equal(number(txFields[3]),7n);
assert.equal(number(txFields[4]),100000n);
assert.equal(number(txFields[5]),recipient);
assert.equal(number(txFields[6]),7n);
assert.equal(txFields[7].length,0);
assert.equal(txFields[8].length,0);
assert.equal(txFields[10].length,1);
const txTrie=new MerklePatriciaTrie({useKeyHashing:false});
await txTrie.put(RLP.encode(nat(0)),raw);
assert.equal(hex(txTrie.root()),template.childHeader[4]);

async function makeEVM(rows) {
  const evm=await createEVM({common:new Common({chain:Mainnet,hardfork:Hardfork.Cancun})});
  for(const target of evm.precompiles.keys()) evm.journal.addAlwaysWarmAddress(target);
  for(const who of [sender,recipient,coinbase]) evm.journal.addAlwaysWarmAddress(addr(who).toString());
  for(const a of rows) if(a.exists) {
    const who=addr(a.address);
    await evm.stateManager.putAccount(who,new Account(BigInt(a.nonce),BigInt(a.balance)));
    if(a.codeHex) await evm.stateManager.putCode(who,bytes(a.codeHex));
    for(const s of a.storage) if(BigInt(s.value))
      await evm.stateManager.putStorage(who,fixed(s.key,32),bigIntToUnpaddedBytes(BigInt(s.value)));
  }
  return evm;
}
function blockContext() {
  return {header:{number:number(bytes(template.childHeader[8])),timestamp,
    coinbase:addr(coinbase),gasLimit:30000000n,baseFeePerGas:2n,
    prevRandao:bytes(template.childHeader[13]),getBlobGasPrice:()=>1n}};
}
// Separate fresh oracle frame: no system-call warmth or gas enters user execution.
async function checkSetter(root,expectedRows) {
  const evm=await makeEVM(parent);
  const system=addr((1n<<160n)-2n);
  await evm.stateManager.putAccount(system,new Account(0n,0n));
  const {execResult:ex}=await evm.runCall({caller:system,origin:system,to:addr(beacon),
    data:root,gasLimit:30000000n,value:0n,skipNonceIncrement:true,block:blockContext()});
  assert(!ex.exceptionError, String(ex.exceptionError?.error));
  assert.equal(ex.returnValue.length,0);
  assert.equal((ex.logs??[]).length,0);
  assert(ex.executionGasUsed>0n);
  for(const slot of get(expectedRows,beacon).storage) {
    const actual=await evm.stateManager.getStorage(addr(beacon),fixed(slot.key,32));
    assert.equal(number(actual),BigInt(slot.value),'canonical setter slot '+slot.key);
    if(BigInt(slot.value)===0n) assert.equal(actual.length,0,'zero slot is absent');
  }
  const account=await evm.stateManager.getAccount(addr(beacon));
  assert.equal(account.nonce,1n); assert.equal(account.balance,13n);
  return String(ex.executionGasUsed);
}
async function frame(rows,expected) {
  const evm=await makeEVM(rows);
  const block=blockContext();
  const {execResult:ex}=await evm.runCall({caller:addr(sender),origin:addr(sender),
    to:addr(recipient),gasLimit:79000n,value:7n,skipNonceIncrement:true,block});
  assert(!ex.exceptionError, String(ex.exceptionError?.error));
  assert.equal(ex.logs.length,1);
  const [emitter,topics,data]=ex.logs[0];
  assert.equal(hex(emitter),hex(fixed(recipient,20)));
  assert.equal(topics.length,0);
  assert.equal(hex(data),expected,'actual independent getter log');
  assert.equal(BigInt(ex.gasRefund??0),0n);
  // Independent gas arithmetic below includes intrinsic gas, 2 cold SLOADs
  // on success (1 on stale read), memory expansion, cold STATICCALL and LOG0.
  const gas=21000n+ex.executionGasUsed;
  assert.equal(gas,expected.startsWith('00'.repeat(32))?26732n:28848n);
  return {gas,logs:ex.logs};
}
function rehash(request) {
  request.blockHash=hex(keccak(RLP.encode(request.childHeader.map(bytes))));
}
async function variant(rootByte,prelude) {
  const root=bytes(rootByte.repeat(32));
  const rows=structuredClone(parent);
  if(prelude) {
    putSlot(rows,index,timestamp);
    putSlot(rows,rootIndex,number(root));
  }
  const systemGas=prelude?await checkSetter(root,rows):null;
  const expected=prelude?'00'.repeat(31)+'01'+hex(root):'00'.repeat(64);
  const {gas,logs}=await frame(rows,expected);
  // The retained envelope transfers 7 wei, base fee 2, priority 3, one blob
  // at price 1. The wrapper only reads storage and emits one log.
  get(rows,sender).nonce='8';
  credit(rows,sender,-gas*5n-131072n-7n);
  credit(rows,recipient,7n);
  credit(rows,coinbase,gas*3n);
  for(const w of template.withdrawals)
    credit(rows,BigInt('0x'+w.addressHex),BigInt(w.amount)*10n**9n);
  const final=await buildStateWitness(rows);
  await checkStateWitness(final,rows);
  let bloom=0n;
  const h=keccak(fixed(recipient,20));
  for(const i of [0,2,4]) bloom|=1n<<BigInt(((h[i]<<8)|h[i+1])&2047);
  const bloomBytes=fixed(bloom,256);
  const receipt=Buffer.concat([Buffer.from([3]),RLP.encode([nat(1),nat(gas),bloomBytes,logs])]);
  const trie=new MerklePatriciaTrie({useKeyHashing:false});
  await trie.put(RLP.encode(nat(0)),receipt);
  const request=structuredClone(template);
  request.accounts=admitted.accounts;
  request.parentHeader[3]=admitted.stateRoot;
  request.expectedParentHash=hex(keccak(RLP.encode(request.parentHeader.map(bytes))));
  request.childHeader[0]=request.expectedParentHash;
  request.childHeader[3]=final.stateRoot;
  request.childHeader[5]=hex(trie.root());
  request.childHeader[6]=hex(bloomBytes);
  request.childHeader[10]=hex(nat(gas));
  request.childHeader[19]=hex(root);
  rehash(request);
  return {request,gas:String(gas),systemGas,log:expected,receiptHex:hex(receipt)};
}
const dir=mkdtempSync(join(tmpdir(),'beacon-read-'));
const path=join(dir,'request.json');
const mode='--beacon-prelude-joint', legacy='--settled-withdrawals-joint';
const fields=[['stateRoot',3],['transactionRoot',4],['receiptsRoot',5],['logsBloom',6],['withdrawalsRoot',16]];
function run(m,r) {
  writeFileSync(path,JSON.stringify(r));
  const out=spawnSync(binary,['--dangerously-enable-unverified-keccak',
    '--dangerously-enable-unverified-secp256k1',m,path],
    {encoding:'utf8',timeout:240000,maxBuffer:33554432});
  assert.equal(out.status,0,out.stderr||out.stdout||String(out.error));
  return JSON.parse(out.stdout);
}
function check(m,r,status) {
  const result=run(m,r); assert.equal(result.status,status,JSON.stringify(result));
  for(const [f,i] of fields) assert.equal(hex(bytes(result[f])),r.childHeader[i],f);
  assert.equal(result.receipts,1);
}
function refuse(m,r,status,reason,index) {
  const result=run(m,r); assert.equal(result.status,status,JSON.stringify(result));
  assert(String(result.reason).endsWith(reason),JSON.stringify(result));
  if(index!==undefined) assert.equal(result.index,index,JSON.stringify(result));
  for(const [f] of fields) assert(!Object.hasOwn(result,f),f);
}
try {
  const a=await variant('19',true), b=await variant('20',true), stale=await variant('19',false);
  const zero=await variant('00',true);
  assert.equal(zero.log,'00'.repeat(31)+'01'+'00'.repeat(32));
  assert.equal(zero.gas,a.gas);
  assert.notEqual(zero.request.childHeader[3],a.request.childHeader[3]);
  assert.notEqual(zero.request.childHeader[5],stale.request.childHeader[5]);
  assert.equal(a.gas,b.gas);
  assert.notEqual(a.gas,stale.gas);
  assert.notEqual(a.request.childHeader[5],b.request.childHeader[5]);
  assert.notEqual(a.request.childHeader[5],stale.request.childHeader[5]);
  check(mode,a.request,'beacon-prelude-withdrawals-bound-checked');
  check(mode,b.request,'beacon-prelude-withdrawals-bound-checked');
  check(legacy,stale.request,'settled-withdrawals-bound-checked');
  check(mode,zero.request,'beacon-prelude-withdrawals-bound-checked');
  refuse(legacy,a.request,'rejected','execution-gas-total-mismatch');
  // The prelude path consumes more gas than the stale header declares.
  // The type-3 adapter rejects at transaction zero, before list finalisation.
  refuse(mode,stale.request,'rejected','declared-gas-total-exceeded',0);
  // Only the receipt is stale: correct changed final state, block hash,
  // transaction root, bloom, gas and withdrawals must not hide the wrong log.
  const wrong=structuredClone(b.request);
  wrong.childHeader[5]=a.request.childHeader[5]; rehash(wrong);
  refuse(mode,wrong,'commitment-refused','receiptRootMismatch');
  const wrongZero=structuredClone(zero.request);
  wrongZero.childHeader[3]=a.request.childHeader[3]; rehash(wrongZero);
  refuse(mode,wrongZero,'commitment-refused','stateRootMismatch');
  console.log(JSON.stringify({checked:4,controls:4,setterComparisons:3,wrapper,
    cases:[a,b,stale,zero].map(x=>({gas:x.gas,systemGas:x.systemGas,log:x.log,receiptHex:x.receiptHex,
      requestSha256:digest(JSON.stringify(x.request)),childHeader:x.request.childHeader}))}));
} finally {rmSync(dir,{recursive:true,force:true});}
