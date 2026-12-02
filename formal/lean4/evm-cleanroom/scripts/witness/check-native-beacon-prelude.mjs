/** Test-only; reuse the already pinned test oracle. */
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {writeFileSync,mkdtempSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {bytes,hex,keccak,RLP,digest,checkSources} from './oracle.mjs';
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
  check(fixture('insert'));
  check(fixture('no-code'));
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
  console.log(JSON.stringify({checked:3,controls,fixtures}));
} finally {rmSync(dir,{recursive:true,force:true});}
