// 16 December 2026. Test-only serialized Cancun gas-ceiling regression.
 // Pinned fixture: 863d1436e00bb48eda39bb70ed6d80f28f026a91:formal/lean4/evm-cleanroom/scripts/witness/check-native-serialized-creation.mjs
 // No implementation or runtime oracle dependency. Keccak below is an independent test calculation.
import {readFileSync,writeFileSync,mkdtempSync,rmSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
import {tmpdir} from 'node:os';
import {join,resolve} from 'node:path';

const fixtureBlob='de9c38bab00f261f643d7ceaebb8af128a8953bd';
const mask=(1n<<64n)-1n;
const rc=[
  0x1n,0x8082n,0x800000000000808an,0x8000000080008000n,
  0x808bn,0x80000001n,0x8000000080008081n,0x8000000000008009n,
  0x8an,0x88n,0x80008009n,0x8000000an,0x8000808bn,
  0x800000000000008bn,0x8000000000008089n,0x8000000000008003n,
  0x8000000000008002n,0x8000000000000080n,0x800an,
  0x800000008000000an,0x8000000080008081n,0x8000000000008080n,
  0x80000001n,0x8000000080008008n];
const rot=[0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14];
const rol=(v,n)=>((v<<BigInt(n))|(v>>BigInt(64-n)))&mask;
function permutation(a) {
  for(const round of rc){
    const c=Array.from({length:5},(_,x)=>a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20]);
    const d=c.map((_,x)=>c[(x+4)%5]^rol(c[(x+1)%5],1));
    const b=Array(25).fill(0n);
    for(let y=0;y<5;y++)for(let x=0;x<5;x++){
      const i=x+5*y; a[i]^=d[x]; b[y+5*((2*x+3*y)%5)]=rol(a[i],rot[i]);
    }
    for(let y=0;y<5;y++)for(let x=0;x<5;x++)
      a[x+5*y]=b[x+5*y]^((~b[(x+1)%5+5*y])&b[(x+2)%5+5*y]);
    a[0]^=round;
  }
}
const check=(v,m)=>{if(!v)throw Error(m);};
const hex=n=>n.toString(16).padStart(n.toString(16).length+(n.toString(16).length%2),'0');
const nat=n=>n===0n?'':hex(n);
const number=s=>s?BigInt('0x'+s):0n;
function keccak(h){
  check(/^(?:[0-9a-f]{2})*$/.test(h),'hex input');
  const data=Array.from(h.match(/../g)??[],s=>parseInt(s,16));
  const count=136-data.length%136;
  data.push(1,...Array(count-1).fill(0));data[data.length-1]|=128;
  const a=Array(25).fill(0n);
  for(let start=0;start<data.length;start+=136){
    for(let i=0;i<136;i++)a[Math.floor(i/8)]^=BigInt(data[start+i])<<BigInt(8*(i%8));
    permutation(a);
  }
  return Array.from({length:32},(_,i)=>hex(Number((a[Math.floor(i/8)]>>BigInt(8*(i%8)))&255n))).join('');
}
function rlp(payload,list=false){
  check(/^(?:[0-9a-f]{2})*$/.test(payload),'RLP hex input');
  const len=payload.length/2;
  if(!list&&len===1&&parseInt(payload,16)<128)return payload;
  if(len<56)return hex((list?192:128)+len)+payload;
  const length=hex(len);
  return hex((list?247:183)+length.length/2)+length+payload;
}
const header=fields=>rlp(fields.map(x=>rlp(x)).join(''),true);
const limit=(1n<<63n)-1n;
function literal(source,name){
  const prefix='const '+name+'=';
  const lines=source.split('\n').filter(l=>l.startsWith(prefix));
  check(lines.length===1&&lines[0].endsWith(';'),'fixture literal '+name);
  return JSON.parse(lines[0].slice(prefix.length,-1));
}
function makeCases(source){
  const f3=literal(source,'f3'), f7=literal(source,'f7');
  check(f3.schemaVersion===3&&f7.schemaVersion===7,'schemas');
  check(f3.accounts.length===4&&f3.transactions.length===1&&f7.transactionFuels.length===1,'inventory');
  check(keccak('')==='c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470','Keccak empty');
  check(keccak('616263')==='4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45','Keccak abc');
  const pw=header(f3.parentHeader), cw=header(f3.childHeader);
  check(pw===f7.parentHeaderRlp&&keccak(pw)===f7.expectedParentHash,'original parent');
  check(keccak(cw)===f7.blockHash&&f3.childHeader[0]===f7.expectedParentHash,'original child');
  const body=rlp(rlp(f3.transactions[0].rawHex),true)+'c0c0';
  check(rlp(cw+body,true)===f7.blockRlp,'original full block');
  const ok={status:'beacon-prelude-withdrawals-bound-checked',stateRoot:f3.childHeader[3],
    transactionRoot:f3.childHeader[4],receiptsRoot:f3.childHeader[5],logsBloom:f3.childHeader[6],
    withdrawalsRoot:f3.childHeader[16],receipts:1};
  const refusal={status:'indeterminate',index:null,reason:'header-pair-refused'};
  const req={...f7,accounts:f3.accounts};
  const rows=[
    ['below',limit,limit-1n,true,'387ee9eb10564045855f9f1a6cc171dc4bb9a19e0cdf129b5882f8e411841359'],
    ['at',limit,limit,true,'8257536024033aad8a685f5865733166fc47f0a8cf83475279fe7a6a1073feb9'],
    ['above',limit,limit+1n,false,'24ebfd33f731fb7ab841cfc155773474f8326c876c9a23e5b0ae81d640d7f2f3'],
    ['above-two',limit-1n,limit+1n,false,'92a592efa205418a90567678c25caadcf453c409fbe76e0c7ce0e4ba7956afdf'],
    ['relative-inner',limit,limit-limit/1024n+1n,true,'5c7d1b2b8b5d39178eae1d1230487db058e8dea756372be2516cd91419b39c11'],
    ['relative-exact',limit,limit-limit/1024n,false,'58935d96bc4b0a7f0d39a5cc738d389413378c0c8604611089029655cfe81dd9'],
    ['relative-upper-exact',limit,limit+limit/1024n,false,'298460d30ab5202c7c6c362bb61dee6bd7c5a0397863a4ed5926b5da9a831d47']];
  const cases=[{id:'original',request:req,expected:ok}];
  for(const [id,p,c,accept,pin] of rows){
    const parent=[...f3.parentHeader], child=[...f3.childHeader];
    parent[9]=nat(p); parent[10]=nat(p/2n);
    const wire=header(parent),ph=keccak(wire);
    child[0]=ph;child[9]=nat(c);
    const childWire=header(child),ch=keccak(childWire);
    check(ch===pin,id+' independent expected digest');
    check(ph===(p===limit?'a13b9acc90780ec2b3342b99c7cafa070c809b1e529bb03d46fc7cb23d9bf757':'de375f1687b0d1a86717b91654bdeb9ebbd101840824cd825e588b984e8005fb'),id+' parent pin');
    check(parent.every((v,i)=>i===9||i===10||v===f3.parentHeader[i]),id+' parent unchanged fields');
    check(child.every((v,i)=>i===0||i===9||v===f3.childHeader[i]),id+' child unchanged fields');
    check(number(parent[10])===number(parent[9])/2n&&parent[15]===child[15],id+' base fee');
    const diff=p>c?p-c:c-p;
    check(accept===(diff<p/1024n&&c<=limit),id+' ceiling model');
    check(number(child[10])<=c,id+' used gas');
    const blockRlp=rlp(childWire+body,true);
    check(blockRlp.length===1376&&blockRlp.endsWith(body),id+' body');
    cases.push({id,request:{...req,parentHeaderRlp:wire,expectedParentHash:ph,blockRlp,blockHash:ch},expected:accept?ok:refusal});
  }
  const above=cases.find(c=>c.id==='above').request;
  cases.push({id:'stale-parent-anchor',request:{...above,expectedParentHash:f7.expectedParentHash},
    expected:{status:'parent-anchor-refused',reason:'parentHashMismatch'}});
  cases.push({id:'stale-child-anchor',request:{...above,blockHash:f7.blockHash},
    expected:{status:'block-hash-refused',reason:'hashMismatch'}});
  check(cases.length===10&&new Set(cases.map(c=>c.id)).size===10,'case count');
  return cases;
}

 // Post-Merge constants are a separate suite: no expected-failure baseline.
 // EIP-3675 and EIP-4399; this fixture never reads PREVRANDAO.
function makePosCases(source){
  const [original]=makeCases(source);
  const f3=literal(source,'f3'), f7=literal(source,'f7');
  const emptyOmmers=keccak('c0');
  check(emptyOmmers==='1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347','empty ommers hash');
  const body=rlp(rlp(f3.transactions[0].rawHex),true)+'c0c0';
  const refusal=side=>({status:'header-constant-refused',reason:side+'Constants'});
  const rows=[original];
  function row(id,pm,cm,expected,stale){
    const parent=[...f3.parentHeader],child=[...f3.childHeader];
    for(const [i,value] of pm)parent[i]=value;
    for(const [i,value] of cm)child[i]=value;
    const parentHeaderRlp=header(parent),ph=keccak(parentHeaderRlp);
    child[0]=ph;
    const cw=header(child),ch=keccak(cw);
    const blockRlp=rlp(cw+body,true);
    check(parent.every((v,i)=>pm.some(([k])=>k===i)||v===f3.parentHeader[i]),id+' parent invariant');
    check(child.every((v,i)=>i===0||cm.some(([k])=>k===i)||v===f3.childHeader[i]),id+' child invariant');
    check(blockRlp.endsWith(body),id+' body invariant');
    check(ph!==f7.expectedParentHash||ch!==f7.blockHash,id+' mutated digest');
    rows.push({id,request:{...original.request,parentHeaderRlp,blockRlp,
      expectedParentHash:stale==='parent'?f7.expectedParentHash:ph,
      blockHash:stale==='child'?f7.blockHash:ch},expected});
  }
  for(const [name,i,value] of [['ommers',1,'00'.repeat(32)],['difficulty',7,'01'],['nonce',14,'00'.repeat(7)+'01']]){
    row('parent-'+name,[[i,value]],[],refusal('parent'));
    row('child-'+name,[],[[i,value]],refusal('child'));
  }
  row('both-constants',[[7,'01']],[[14,'00'.repeat(7)+'01']],refusal('parent'));
  row('stale-parent-constant',[[7,'01']],[],{status:'parent-anchor-refused',reason:'parentHashMismatch'},'parent');
  row('stale-child-constant',[[7,'01']],[[7,'01']],{status:'block-hash-refused',reason:'hashMismatch'},'child');
  row('parent-extra-data-32',[[12,'a5'.repeat(32)]],[],original.expected);
  row('child-extra-data-32',[],[[12,'5a'.repeat(32)]],original.expected);
  row('nonzero-prev-randao',[[13,'23'.repeat(32)]],[[13,'ab'.repeat(32)]],original.expected);
  check(rows.length===13&&new Set(rows.map(c=>c.id)).size===13,'post-Merge case count');
  return rows;
}


 // Pair admission and executed totals, separately from gas ceiling and PoS constants.
 // The original signed creation has no blobs and does not observe the changed
 // parent-only fields. Positive rows preserve the child fee and state environment.
function makeFeeCases(source){
  const [original]=makeCases(source);
  const f3=literal(source,'f3'), f7=literal(source,'f7');
  const p0=f3.parentHeader,c0=f3.childHeader;
  const target=number(p0[9])/2n, childUsed=number(c0[10]), blob=131072n;
  check(number(p0[10])===target&&number(c0[15])===2n&&number(p0[15])===2n,'fee fixture');
  check(number(p0[17])===3n*blob&&number(c0[17])===0n&&number(c0[18])===0n,'blob fixture');
  const pairRefused={status:'indeterminate',index:null,reason:'header-pair-refused'};
  const totals=reason=>({status:'rejected',index:null,reason});
  const body=rlp(rlp(f3.transactions[0].rawHex),true)+'c0c0';
  const cases=[original];
  const row=(id,pm,cm,expected)=>{
    const parent=[...p0],child=[...c0];
    for(const [i,v] of pm)parent[i]=nat(v);
    for(const [i,v] of cm)child[i]=nat(v);
    const parentHeaderRlp=header(parent),ph=keccak(parentHeaderRlp);
    child[0]=ph;
    const cw=header(child),ch=keccak(cw),blockRlp=rlp(cw+body,true);
    check(parent.every((v,i)=>pm.some(([k])=>k===i)||v===p0[i]),id+' parent invariant');
    check(child.every((v,i)=>i===0||cm.some(([k])=>k===i)||v===c0[i]),id+' child invariant');
    check(ph!==f7.expectedParentHash||ch!==f7.blockHash,id+' changed digest');
    check(blockRlp.endsWith(body),id+' body');
    cases.push({id,request:{...original.request,parentHeaderRlp,expectedParentHash:ph,blockRlp,blockHash:ch},expected});
  };
  row('parent-number-gap',[[8,number(p0[8])-1n]],[],pairRefused);
  row('parent-time-equal',[[11,number(c0[11])]],[],pairRefused);
  row('parent-time-later',[[11,number(c0[11])+1n]],[],pairRefused);
  row('parent-time-earlier',[[11,number(p0[11])-1n]],[],original.expected);
  row('parent-gas-above-limit',[[10,number(p0[9])+1n]],[],pairRefused);
  row('child-gas-above-limit',[],[[10,number(c0[9])+1n]],pairRefused);
  row('fee-minimum-upward-increment',[[10,target+1n],[15,1n]],[],original.expected);
  row('fee-missing-upward-increment',[[10,target+1n]],[],pairRefused);
  row('fee-downward-rounding-zero',[[10,0n]],[],original.expected);
  row('child-fee-too-low',[],[[15,1n]],pairRefused);
  row('child-fee-too-high',[],[[15,3n]],pairRefused);
  row('child-gas-total-low',[],[[10,childUsed-1n]],totals('execution-gas-total-mismatch'));
  row('child-gas-total-high',[],[[10,childUsed+1n]],totals('execution-gas-total-mismatch'));
  row('parent-blob-nonmultiple',[[17,1n]],[],pairRefused);
  row('parent-blob-overmaximum',[[17,7n*blob]],[],pairRefused);
  row('child-blob-nonmultiple',[],[[17,1n]],pairRefused);
  row('child-blob-overmaximum',[],[[17,7n*blob]],pairRefused);
  row('child-blob-total-mismatch',[],[[17,blob]],totals('blob-gas-total-mismatch'));
  row('excess-recurrence-mismatch',[[17,4n*blob]],[],pairRefused);
  row('excess-recurrence-correct',[[17,4n*blob]],[[18,blob]],original.expected);
  row('excess-resource-refusal',[[18,64n*3338477n+1n]],[[18,64n*3338477n+1n]],{status:'indeterminate',index:null,reason:'blob-fee-resource-limit'});
  check(cases.length===22&&new Set(cases.map(c=>c.id)).size===22,'fee case count');
  return cases;
}

// JSON.parse alone discards earlier duplicate members. The native response
// contract is a flat object of unique decoded names and scalar values.
// JSON.parse has already validated the whole syntax; scan its wire members too.
// The only numeric response member is the receipt count, exactly one.
// Compare decimal significand and exponent without IEEE-754 rounding.
function exactlyOne(token){
  const m=/^([0-9]+)(?:\.([0-9]+))?(?:[eE]([+-]?[0-9]+))?$/.exec(token);
  if(!m)return false;
  const fraction=m[2]??'';
  const digits=(m[1]+fraction).replace(/^0+/,'');
  const significant=digits.replace(/0+$/,'');
  if(significant!=='1')return false;
  const scale=fraction.length-(digits.length-significant.length);
  const exponent=m[3]??'0';
  const magnitude=exponent.replace(/^[+-]/,'').replace(/^0+/,'')||'0';
  return magnitude===String(Math.abs(scale))&&
    (scale===0||(exponent.startsWith('-')===(scale<0)));
}
function checkUniqueScalarMembers(c,raw){
  const member=/[ \t\r\n]*("(?:[^"\\]|\\.)*")[ \t\r\n]*:[ \t\r\n]*("(?:[^"\\]|\\.)*"|null|true|false|-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)[ \t\r\n]*([,}])/y;
  member.lastIndex=raw.indexOf('{')+1;
  const seen=new Set();
  for(;;){
    const m=member.exec(raw);
    check(m!==null,c.id+' non-scalar wire member');
    const name=JSON.parse(m[1]);
    check(!seen.has(name),c.id+' duplicate wire member '+name);
    seen.add(name);
    if(Object.hasOwn(c.expected,name)&&typeof c.expected[name]==='number')
      check(c.expected[name]===1&&exactlyOne(m[2]),c.id+' inexact numeric wire member '+name);
    if(m[3]==='}')break;
  }
  check(/^[ \t\r\n]*$/.test(raw.slice(member.lastIndex)),c.id+' trailing wire data');
  check(seen.size===Object.keys(c.expected).length,c.id+' wire member count');
}
function checkProcess(c,p){
  check(!p.error&&!p.signal&&p.status===0,c.id+' process failure');
  check(typeof p.stdout==='string',c.id+' missing stdout');
  const actual=JSON.parse(p.stdout),expected=c.expected;
  check(actual!==null&&typeof actual==='object'&&!Array.isArray(actual),c.id+' response object');
  checkUniqueScalarMembers(c,p.stdout);
  check(Object.keys(actual).length===Object.keys(expected).length,c.id+' response key count');
  for(const k of Object.keys(expected))
    check(Object.hasOwn(actual,k)&&actual[k]===expected[k],c.id+' response '+k);
}
function selftest(cases){
  let good=0,bad=0,wireGood=0,wireBad=0;
  const mock=c=>({status:0,signal:null,stdout:JSON.stringify(c.expected)});
  const rejects=(c,p)=>{let failed=false;try{checkProcess(c,p)}catch{failed=true}
    check(failed,c.id+' accepted falsification');bad++;};
  for(const c of cases){
    const p=mock(c);checkProcess(c,p);good++;
    const keys=Object.keys(c.expected);
    const reversed=Object.fromEntries([...keys].reverse().map(k=>[k,c.expected[k]]));
    const escaped=k=>'"\\u'+k.charCodeAt(0).toString(16).padStart(4,'0')+k.slice(1)+'"';
    for(const raw of [' \r\n'+JSON.stringify(reversed,null,2)+'\t',
      '{'+keys.map(k=>escaped(k)+':'+JSON.stringify(c.expected[k])).join(',')+'}',
      JSON.stringify(c.expected).replace(/:1(?=[,}])/g,':1.0')]){
      checkProcess(c,{...p,stdout:raw});wireGood++;
    }
    if(c.expected.receipts===1){
      for(const token of ['0.1e1','10e-1','100e-0002','0.0001E+0004','1e-0','1.000e+0']){
        checkProcess(c,{...p,stdout:p.stdout.replace('"receipts":1','"receipts":'+token)});
        wireGood++;
      }
      for(const token of ['1.00000000000000000001','0.99999999999999999999',
        '100000000000000000001e-20','99999999999999999999e-20',
        '1e999999999999999999999','1e-999999999999999999999','-1','"1"'])
        rejects(c,{...p,stdout:p.stdout.replace('"receipts":1','"receipts":'+token)});
    }
    for(const k of keys){
      for(const raw of [
        '{'+JSON.stringify(k)+':null,'+p.stdout.slice(1),
        p.stdout.slice(0,-1)+','+JSON.stringify(k)+':'+JSON.stringify(c.expected[k])+'}',
        '{'+escaped(k)+':null,'+p.stdout.slice(1),
        '{'+JSON.stringify(k)+':{"hidden":true},'+p.stdout.slice(1)]){
        rejects(c,{...p,stdout:raw});wireBad++;
      }
    }
    for(const k of Object.keys(c.expected)){
      const missing={...c.expected};delete missing[k];
      rejects(c,{...p,stdout:JSON.stringify(missing)});
      rejects(c,{...p,stdout:JSON.stringify({...c.expected,[k]:c.expected[k]===null?0:null})});
    }
    rejects(c,{...p,stdout:JSON.stringify({...c.expected,unexpected:true})});
    for(const q of [{status:1},{signal:'SIGKILL',status:null},{error:Error('timeout')},
      {stdout:''},{stdout:'{}'},{stdout:'null'},{stdout:'[]'},{stdout:p.stdout+' extra'},{stdout:null}])
      rejects(c,{...p,...q});
    for(const other of cases){
      if(JSON.stringify(other.expected)!==JSON.stringify(c.expected))rejects(c,mock(other));
    }
  }
  return {cases:cases.length,acceptedMockResponses:good,rejectedMockResponses:bad,acceptedWireControls:wireGood,rejectedDuplicateWireControls:wireBad};
}


 // The creation fixture has a hidden sibling. Update only the two known leaves
 // and insert the created account; independently reproduce the committed root.
function decodeRlp(h){
  function item(i){
    const t=parseInt(h.slice(i,i+2),16);check(Number.isInteger(t),'RLP tag');i+=2;
    if(t<128)return [h.slice(i-2,i),i];
    const list=t>=192;let n=t-(list?192:128);
    if(n>55){const w=n-55;n=Number(number(h.slice(i,i+2*w)));i+=2*w;}
    const end=i+2*n;check(end<=h.length,'RLP bound');
    if(!list)return [h.slice(i,end),end];
    const out=[];while(i<end){let [v,j]=item(i);out.push(v);i=j;}
    check(i===end,'RLP list boundary');return [out,end];
  }
  const [v,i]=item(0);check(i===h.length,'RLP trailing');
  check(encodeRlp(v)===h,'canonical fixture RLP');return v;
}
function encodeRlp(x){return Array.isArray(x)?rlp(x.map(encodeRlp).join(''),true):rlp(x);}
function replayState(f){
  const [sender,coinbase,target,beacon]=f.accounts;
  const original=sender.accountProof[0], branch=decodeRlp(original);
  check(branch.length===17&&keccak(original)===f.parentHeader[3],'parent branch');
  const key=a=>keccak(BigInt(a.address).toString(16).padStart(40,'0'));
  const index=a=>parseInt(key(a)[0],16);
  const si=index(sender),ci=index(coinbase),ti=index(target),bi=index(beacon);
  check(new Set([si,ci,ti,bi]).size===4,'distinct paths');
  check(branch[ti]===''&&branch[bi]==='','authenticated absence');
  const gas=number(f.childHeader[10]),empty=f.childHeader[16],ec=keccak('');
  const before=branch.slice();
  for(const [a,i,delta,nonce] of [[sender,si,-3n*gas,1n],[coinbase,ci,gas,1n]]){
    const wire=a.accountProof[1], leaf=decodeRlp(wire);
    check(keccak(wire)===branch[i]&&leaf[0]==='3'+key(a).slice(1),'known leaf path');
    const fields=decodeRlp(leaf[1]);
    check(fields.length===4&&fields[2]===empty&&fields[3]===ec,'known account fields');
    fields[0]=nat(nonce);fields[1]=nat(number(fields[1])+delta);
    branch[i]=keccak(encodeRlp([leaf[0],encodeRlp(fields)]));
  }
  const slotKey=keccak('02'.padStart(64,'0'));
  const storage=keccak(encodeRlp(['20'+slotKey,encodeRlp('2a')]));
  const account=encodeRlp(['01','',storage,keccak('01')]);
  branch[ti]=keccak(encodeRlp(['3'+key(target).slice(1),account]));
  check(branch.every((x,i)=>[si,ci,ti].includes(i)||x===before[i]),'unseen siblings preserved');
  const root=encodeRlp(branch);
  check(keccak(root)===f.childHeader[3]&&branch[bi]==='','post-state and absence root');
  return {...beacon,accountProof:[root]};
}
function makeReplayCases(source){
  const f=literal(source,'f3'),original=literal(source,'f7'),proof=replayState(f);
  const empty=f.childHeader[16], zeroBloom='00'.repeat(256);
  const body=rlp(rlp(f.transactions[0].rawHex),true)+'c0c0';
  check(rlp(header(f.childHeader)+body,true)===original.blockRlp,'original body');
  const cases=[];
  // All successors are empty: no transaction or withdrawal; the authenticated
  // EIP-4788 account is absent, so the prelude is a no-op.
  function chain(overAt=-1){
    let parent=f.parentHeader.slice();parent[9]=nat(limit);parent[10]=nat(limit/2n);
    const parentHeaderRlp=header(parent),expectedParentHash=keccak(parentHeaderRlp);
    const blocks=[],hashes=[];
    for(let i=0;i<3;i++){
      let child=i===0?f.childHeader.slice():parent.slice();
      child[0]=keccak(header(parent));child[9]=nat(i===overAt?limit+1n:limit);
      if(i>0){
        child[4]=empty;child[5]=empty;child[6]=zeroBloom;child[8]=nat(number(parent[8])+1n);
        child[10]='';child[11]=nat(number(parent[11])+12n);child[17]='';child[18]='';
      }
      const p=number(parent[9]),used=number(parent[10]),fee=number(parent[15]),target=p/2n;
      const next=used===target?fee:used>target?fee+((fee*(used-target)/target/8n)||1n):fee-fee*(target-used)/target/8n;
      check(number(child[15])===next,'fee recurrence');
      check(number(child[9])>p-p/1024n&&number(child[9])<p+p/1024n,'relative bound');
      check(child[3]===f.childHeader[3]&&child[16]===empty,'state and withdrawals commitment');
      const cw=header(child),hash=keccak(cw);
      blocks.push({blockHash:hash,blockRlp:rlp(cw+(i===0?body:'c0c0c0'),true),
        accounts:i===0?f.accounts:[proof],transactionFuels:i===0?original.transactionFuels:[]});
      hashes.push(hash);parent=child;
    }
    return {request:{schemaVersion:9,parentHeaderRlp,expectedParentHash,blocks},hashes};
  }
  const ok=chain();
  for(let n=1;n<=3;n++)cases.push({id:'prefix-'+n,request:{...ok.request,blocks:ok.request.blocks.slice(0,n)},
    expected:{status:'replay-checked',blocks:n,lastBlockHash:ok.hashes[n-1],stateRoot:f.childHeader[3]}});
  for(let i=0;i<3;i++){
    const c=chain(i),expected={status:'replay-refused',index:i,failure:{status:'indeterminate',index:null,reason:'header-pair-refused'}};
    cases.push({id:'cap-at-'+i,request:c.request,expected});
    if(i<2){
      const malformed=JSON.parse(JSON.stringify(c.request));
      malformed.blocks[i+1].transactionFuels=Array(257).fill('1');
      cases.push({id:'cap-before-transport-'+i,request:malformed,expected});
    }
  }
  const malformed=JSON.parse(JSON.stringify(ok.request));
  malformed.blocks[2].transactionFuels=Array(257).fill('1');
  cases.push({id:'valid-prefix-before-transport',request:malformed,
    expected:{status:'replay-input-refused',index:2,failure:{status:'indeterminate',reason:'transaction-list-resource-limit'}}});
  check(cases.length===9,'replay inventory');
  return cases;
}
 // The CLI emits canonical integer tokens; require those exact tokens, not
 // floating-point-rounded JSON numbers. Accept member order and string escapes.
function checkReplayProcess(c,p){
  check(!p.error&&!p.signal&&p.status===0&&typeof p.stdout==='string',c.id+' process');
  JSON.parse(p.stdout);
  const raw=p.stdout, token=/[ \t\r\n]*("(?:[^"\\]|\\.)*"|null|true|false|-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|[{}:,])/y;
  let i=0;
  function next(){token.lastIndex=i;const m=token.exec(raw);check(m!==null,c.id+' token');i=token.lastIndex;return m[1];}
  function value(expected,first){
    const t=first??next();
    if(expected!==null&&typeof expected==='object'){
      check(t==='{',c.id+' object');
      const seen=new Set();
      let k=next();
      while(k!=='}'){
        check(k.startsWith('"'),c.id+' key');const name=JSON.parse(k);
        check(Object.hasOwn(expected,name)&&!seen.has(name),c.id+' unknown/duplicate '+name);
        seen.add(name);check(next()===':',c.id+' colon');value(expected[name]);
        const delim=next();if(delim==='}')break;
        check(delim===',',c.id+' delimiter');k=next();check(k!=='}',c.id+' trailing comma');
      }
      check(seen.size===Object.keys(expected).length,c.id+' missing field');
    }else if(typeof expected==='number')check(t===String(expected),c.id+' integer token');
    else check(JSON.parse(t)===expected,c.id+' scalar');
  }
  value(c.expected);check(/^[ \t\r\n]*$/.test(raw.slice(i)),c.id+' trailing');
}
function replaySelftest(cases){
  let good=0,bad=0,wireGood=0;
  for(const c of cases){
    const mock=stdout=>({status:0,signal:null,stdout});
    const s=JSON.stringify(c.expected);
    const reject=(raw,extra={})=>{let failed=false;try{checkReplayProcess(c,{...mock(raw),...extra});}catch{failed=true;}check(failed,c.id+' false pass');bad++;};
    checkReplayProcess(c,mock(s));good++;
    const reversed=Object.fromEntries(Object.entries(c.expected).reverse());
    for(const raw of [' \n'+JSON.stringify(reversed,null,2)+'\t',s.replace(/"status"/g,'"\\u0073tatus"')]){
      checkReplayProcess(c,mock(raw));wireGood++;
    }
    for(const [k,v] of Object.entries(c.expected)){
      const missing={...c.expected};delete missing[k];reject(JSON.stringify(missing));
      reject(JSON.stringify({...c.expected,[k]:v===null?false:null}));
      reject('{'+JSON.stringify(k)+':null,'+s.slice(1));
      reject(s.slice(0,-1)+','+JSON.stringify(k)+':'+JSON.stringify(v)+'}');
      if(typeof v==='number')for(const x of [String(v)+'.00000000000000000001',String(v)+'.0', '"'+v+'"'])
        reject(s.replace(JSON.stringify(k)+':'+v,JSON.stringify(k)+':'+x));
      if(v!==null&&typeof v==='object')for(const [j,w] of Object.entries(v)){
        const nested={...v};delete nested[j];reject(JSON.stringify({...c.expected,[k]:nested}));
        reject(JSON.stringify({...c.expected,[k]:{...v,[j]:w===null?false:null}}));
        reject(s.replace(JSON.stringify(v),'{'+JSON.stringify(j)+':null,'+JSON.stringify(v).slice(1)));
      }
    }
    for(const extra of [{status:1},{signal:'SIGKILL',status:null},{error:Error('timeout')}])reject(s,extra);
    for(const raw of ['','{}','null','[]',s+' extra'])reject(raw);
    for(const other of cases)if(JSON.stringify(other.expected)!==s)reject(JSON.stringify(other.expected));
  }
  return {cases:cases.length,acceptedMockResponses:good,rejectedMockResponses:bad,acceptedWireControls:wireGood};
}


// Test-only boundary adapters; published cases from issues #846/#858, 16 December 2026.

function emptyFeeCases(source){
 const f=literal(source,'f3'),original=literal(source,'f7'),beacon=f.accounts[3],empty=keccak('80'),max=(1n<<256n)-1n;
 let assertions=0;const test=(ok,m)=>{check(ok,m);assertions++};
 test(keccak('')==='c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470','known empty');
 test(empty===f.childHeader[16],'empty trie root');
 test(keccak(header(f.parentHeader))===original.expectedParentHash,'original header');
 const branch=decodeRlp(beacon.accountProof[0]),key=keccak(BigInt(beacon.address).toString(16).padStart(40,'0'));
 test(branch.length===17&&branch[parseInt(key[0],16)]===''&&keccak(beacon.accountProof[0])===f.parentHeader[3],'authenticated beacon absence');
 test(beacon.accountProof.length===1&&beacon.codeHex===''&&beacon.storage.length===0,'absence inventory');
 const calculate=(l,u,b)=>{const t=l/2n,d=u-t,q=b*(d<0n?-d:d)/(8n*t);return d<0n?b-q:d>0n?b+(q||1n):b};
 const reference=(l,u,b)=>{let t=l/2n;if(u===t)return b;return u>t?b+((b*(u-t)/t/8n)||1n):b-b*(t-u)/t/8n};
 let arithmetic=0;
 for(const l of [5000n,5001n,30000000n,30000001n,(1n<<63n)-1n])
 for(const u of [0n,1n,l/2n-1n,l/2n,l/2n+1n,l-1n,l])
 for(const b of [0n,1n,7n,8n,9n,1000000000n,(1n<<255n),max]){
   test(calculate(l,u,b)===reference(l,u,b),'integer recurrence');arithmetic++;
 }
 const profiles=[
 ['full-up',30000000n,30000000n,1000000000n,1125000000n],
 ['empty-down',30000000n,0n,1000000000n,875000000n],
 ['odd-target',5001n,2500n,20000n,20000n],
 ['odd-full-up',5001n,5001n,20000n,22501n],
 ['odd-below',5001n,2499n,20000n,19999n],
 ['odd-above',5001n,2501n,40000n,40002n],
 ['min-up',5000n,2501n,1n,2n],
 ['down-round-zero',5000n,0n,7n,7n],
 ['down-round-one',5000n,0n,8n,7n],
 ['zero-neutral',5000n,2500n,0n,0n],
 ['zero-up',5000n,2501n,0n,1n],
 ['max-neutral',5000n,2500n,max,max],
 ['max-down',5000n,0n,max,max-max/8n],
 ['max-up-overflow',5000n,2501n,max,max+max/20000n],
 ['large-product', (1n<<63n)-1n,0n,max,max-max/8n]
 ];
 const cases=[],refused={status:'indeterminate',index:null,reason:'header-pair-refused'};
 const good={status:'beacon-prelude-withdrawals-bound-checked',stateRoot:f.parentHeader[3],transactionRoot:empty,receiptsRoot:empty,logsBloom:'00'.repeat(256),withdrawalsRoot:empty,receipts:0};
 for(const [id,l,u,b,e] of profiles){
   test(calculate(l,u,b)===e,id+' literal expected fee');
   const parent=f.parentHeader.slice();parent[9]=nat(l);parent[10]=nat(u);parent[15]=nat(b);
   const parentHeaderRlp=header(parent),expectedParentHash=keccak(parentHeaderRlp);
   const choices=e>max?[['wrap',e&max],['clamp',max]]:[['exact',e],...(e>0n?[['minus-one',e-1n]]:[]),...(e<max?[['plus-one',e+1n]]:[])];
   for(const [kind,v] of choices){
     const child=f.childHeader.slice();
     child[0]=expectedParentHash;child[3]=parent[3];child[4]=empty;child[5]=empty;
     child[6]=good.logsBloom;child[9]=nat(l);child[10]='';child[15]=nat(v);child[17]='';child[18]='';
     const cw=header(child),blockHash=keccak(cw),blockRlp=rlp(cw+'c0c0c0',true);
     test(decodeRlp(parentHeaderRlp).every((x,i)=>x===parent[i]),id+' parent roundtrip');
     const d=decodeRlp(blockRlp);
     test(d.length===4&&d[0].every((x,i)=>x===child[i])&&d.slice(1).every(x=>Array.isArray(x)&&x.length===0),id+' full block roundtrip');
     test(child[0]===keccak(header(parent))&&child[3]===keccak(beacon.accountProof[0]),id+' anchors');
     test(child[15].length<=64&&parent[15].length<=64&&number(child[15])===v,id+' fee width');
     test(l>=5000n&&l<=limit&&u<=l&&number(child[10])===0n,id+' gas');
     test(number(parent[17])===393216n&&number(parent[18])===0n&&child[18]==='',id+' blob recurrence');
     test(child[16]===empty&&child[4]===empty&&child[5]===empty,id+' empty commitments');
     cases.push({id:id+'-'+kind,request:{schemaVersion:7,parentHeaderRlp,expectedParentHash,blockRlp,blockHash,accounts:[beacon],transactionFuels:[]},expected:kind==='exact'?good:refused});
   }
 }
 test(new Set(cases.map(c=>c.id)).size===cases.length,'unique ids');
 test(new Set(cases.map(c=>c.request.blockHash)).size===cases.length,'unique block hashes');
 return {cases,assertions,arithmetic};
}

function blobCapCases(source){
 const f=literal(source,'f3'),original=literal(source,'f7'),beacon=f.accounts[3],empty=keccak('80'),g=131072n,d=3338477n,cap=64n*d,target=3n*g,max64=(1n<<64n)-1n;
 let assertions=0;const test=(ok,m)=>{check(ok,m);assertions++};
 test(keccak('')==='c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470','known empty');
 test(keccak('616263')==='4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45','known abc');
 test(keccak(header(f.parentHeader))===original.expectedParentHash,'original parent');
 const branch=decodeRlp(beacon.accountProof[0]),key=keccak(BigInt(beacon.address).toString(16).padStart(40,'0'));
 test(branch.length===17&&branch[parseInt(key[0],16)]===''&&keccak(beacon.accountProof[0])===f.parentHeader[3],'beacon absence');
 test(beacon.accountProof.length===1&&beacon.codeHex===''&&beacon.storage.length===0,'witness shape');
 const series=e=>{let n=1n,term=d,total=0n;while(term){total+=term;term=term*e/(d*n);n++;check(n<1000n,'oracle bound');}return {fee:total/d,terms:Number(n-1n)}};
 const recurrence=(e,u)=>e+u>target?e+u-target:0n;
 const below=cap/g*g,above=below+g;
 test(below===213516288n+131072n&&above===213909504n-131072n,'check distinct whole blob boundaries');
 test(below<=cap&&above>cap&&below%g===0n&&above%g===0n,'reachable lattice');
 const profiles=[
 ['zero',0n,0n,0n],['saturated',g,0n,0n],['exact-target',g,2n*g,0n],
 ['above-target',g,3n*g,g],['full-parent',0n,6n*g,3n*g],
 ['cap-minus-one',cap-1n,target,cap-1n],['cap',cap,target,cap],['cap-plus-one',cap+1n,target,cap+1n],
 ['reachable-last',below-3n*g,6n*g,below],['reachable-first',below,4n*g,above],
 ['u64-overflow',max64,6n*g,max64+3n*g]];
 const cases=[],pair={status:'indeterminate',index:null,reason:'header-pair-refused'},resource={status:'indeterminate',index:null,reason:'blob-fee-resource-limit'},missing={status:'indeterminate',index:null,reason:'beacon-roots-account-unavailable'};
 const good={status:'beacon-prelude-withdrawals-bound-checked',stateRoot:f.parentHeader[3],transactionRoot:empty,receiptsRoot:empty,logsBloom:'00'.repeat(256),withdrawalsRoot:empty,receipts:0};
 const fees=[];
 for(const [id,e,u,x] of profiles){
   test(recurrence(e,u)===x,id+' recurrence');
   if(x<=cap+g){const k=series(x);test(k.terms<512&&k.fee>0n,id+' finite price');fees.push({id,excess:String(x),price:String(k.fee),terms:k.terms,resourceRefused:x>cap});}
   const p=f.parentHeader.slice();p[17]=nat(u);p[18]=nat(e);const parentHeaderRlp=header(p),expectedParentHash=keccak(parentHeaderRlp);
   const variants=x>max64?[['wrap',x&max64,[],pair],['clamp',max64,[beacon],pair]]:[
     ['exact',x,[beacon],x<=cap?good:resource],
     ...(x>0n?[['minus-one',x-1n,[beacon],pair]]:[]),
     ['plus-one',x+1n,[beacon],pair],
     ['missing-witness',x,[],x<=cap?missing:resource]];
   for(const [kind,v,accounts,expected] of variants){
     const c=f.childHeader.slice();c[0]=expectedParentHash;c[3]=p[3];c[4]=empty;c[5]=empty;c[6]=good.logsBloom;c[10]='';c[17]='';c[18]=nat(v);
     const cw=header(c),blockHash=keccak(cw),blockRlp=rlp(cw+'c0c0c0',true),decoded=decodeRlp(blockRlp);
     test(decodeRlp(parentHeaderRlp).every((v,i)=>v===p[i]),id+' parent wire');
     test(decoded.length===4&&decoded[0].every((v,i)=>v===c[i])&&decoded.slice(1).every(v=>Array.isArray(v)&&v.length===0),id+' block wire');
     test(c[0]===keccak(header(p))&&c[3]===keccak(beacon.accountProof[0]),id+' anchors');
     test(p[17].length<=16&&p[18].length<=16&&c[18].length<=16&&number(c[18])===v,id+' uint64 fields');
     test(number(p[17])%g===0n&&number(p[17])<=6n*g&&c[17]==='',id+' usage');
     test(c[16]===empty&&c[4]===empty&&c[5]===empty,id+' roots');
     test(number(p[10])===number(p[9])/2n&&p[15]===c[15],id+' base fee neutral');
     cases.push({id:id+'-'+kind,request:{schemaVersion:7,parentHeaderRlp,expectedParentHash,blockRlp,blockHash,accounts,transactionFuels:[]},expected});
   }
 }
 test(new Set(cases.map(c=>c.id)).size===cases.length,'unique ids');
 return {cases,assertions,fees,cap:String(cap),below:String(below),above:String(above)};
}

function gasFloorCases(source){
 const f=literal(source,'f3'),orig=literal(source,'f7'),beacon=f.accounts[3],empty=keccak('80'),cases=[];
 let assertions=0,arithmetic=0;
 const test=(ok,msg)=>{check(ok,msg);assertions++};
 test(keccak('')==='c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470','empty hash');
 test(keccak('616263')==='4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45','abc hash');
 test(keccak(header(f.parentHeader))===orig.expectedParentHash,'parent hash');
 const root=beacon.accountProof[0],branch=decodeRlp(root),key=keccak(BigInt(beacon.address).toString(16).padStart(40,'0'));
 test(beacon.accountProof.length===1&&branch.length===17&&branch[parseInt(key[0],16)]===''&&keccak(root)===f.parentHeader[3]&&beacon.codeHex===''&&beacon.storage.length===0,'absence witness');
 const good={status:'beacon-prelude-withdrawals-bound-checked',stateRoot:f.parentHeader[3],transactionRoot:empty,receiptsRoot:empty,logsBloom:'00'.repeat(256),withdrawalsRoot:empty,receipts:0};
 const bad={status:'indeterminate',index:null,reason:'header-pair-refused'},missing={status:'indeterminate',index:null,reason:'beacon-roots-account-unavailable'};
 const abs=x=>x<0n?-x:x;
 const model=(p,c)=>p>=5000n&&c>=5000n&&c<(1n<<63n)&&abs(p-c)<p/1024n;
 const interval=(p,c)=>p>=5000n&&c>=5000n&&c<(1n<<63n)&&c>p-p/1024n&&c<p+p/1024n;
 for(let p=4980n;p<=6200n;p++)for(let d=-8n;d<=8n;d++){test(model(p,p+d)===interval(p,p+d),'arithmetic equivalence');arithmetic++;}
 for(const p of [4999n,5000n,5001n,5119n,5120n,5121n,6143n,6144n,6145n]){
  const b=p/1024n,targets=[...new Set([p-b-1n,p-b,p-b+1n,p,p+b-1n,p+b,p+b+1n,4999n,5000n])];
  const parent=f.parentHeader.slice();parent[9]=nat(p);parent[10]=nat(p/2n);
  const parentHeaderRlp=header(parent),expectedParentHash=keccak(parentHeaderRlp);
  test(number(parent[10])===p/2n&&number(parent[15])===number(f.childHeader[15]),'neutral fee');
  for(const c of targets){
   const child=f.childHeader.slice();child[0]=expectedParentHash;child[3]=parent[3];child[4]=empty;child[5]=empty;child[6]=good.logsBloom;child[9]=nat(c);child[10]='';child[17]='';child[18]='';
   const cw=header(child),blockHash=keccak(cw),blockRlp=rlp(cw+'c0c0c0',true),decoded=decodeRlp(blockRlp);
   test(decodeRlp(parentHeaderRlp).every((v,i)=>v===parent[i]),'parent wire');
   test(decoded.length===4&&decoded[0].every((v,i)=>v===child[i])&&decoded.slice(1).every(v=>Array.isArray(v)&&v.length===0),'child wire');
   test(number(decoded[0][9])===c&&number(decoded[0][10])===0n&&decoded[0][0]===keccak(parentHeaderRlp),'child gas and link');
   test(child[3]===keccak(root)&&child[16]===empty&&child[4]===empty&&child[5]===empty,'commitments');
   test(model(p,c)===interval(p,c),'oracle agreement');arithmetic++;
   const request={schemaVersion:7,parentHeaderRlp,expectedParentHash,blockRlp,blockHash,accounts:[beacon],transactionFuels:[]};
   cases.push({id:p+'-'+c,request,expected:model(p,c)?good:bad});
   if(c===p)cases.push({id:p+'-'+c+'-missing',request:{...request,accounts:[]},expected:model(p,c)?missing:bad});
  }
 }
 test(new Set(cases.map(c=>c.id)).size===cases.length,'unique ids');
 return {cases,assertions,arithmetic};
}

const boundarySuites={
  'empty-fee': {generate:emptyFeeCases,rows:[["full-up-exact","5f7e1e5e806d51f7fb3ef6f746446094f54bd07fceabe1a9ca90973c3f6cb30e","beacon-prelude-withdrawals-bound-checked"],["full-up-minus-one","91a03dd44cc39fddea1834a92429ce8c554da328adcd15160dc857d2da8684e0","header-pair-refused"],["full-up-plus-one","227feca9726d4be011175b7a2132199d41557a0be2f444efd6cad935adef7295","header-pair-refused"],["empty-down-exact","ee55fe8ca979f7c44323672d9e0d084d41ca6cace9dc5f84c60e97409ef25659","beacon-prelude-withdrawals-bound-checked"],["empty-down-minus-one","63c4a58c3cb4c57af1dded5393f50782f46ba9a9b1d6e9daea419ab00e13dbc8","header-pair-refused"],["empty-down-plus-one","34f021a59922125986a68081a4fdf60fbe9714a44d34ecf8b06c9cd6b400dc44","header-pair-refused"],["odd-target-exact","03350ae8daeccbaa13693f055c695b4116cbc87823e41b86905e5f166d7b3869","beacon-prelude-withdrawals-bound-checked"],["odd-target-minus-one","8fcd5ccb3cdb7f7328469c8448a5f25755e425c7323d053cf1d78570c6329fae","header-pair-refused"],["odd-target-plus-one","0ecf4e8be3602c361075074d59583d3643681ae0e5f640f678443fcdcc4858e4","header-pair-refused"],["odd-full-up-exact","fa8fedb432c2694c96aa061d17b28ae88558142f9bebf1a462811c4998ae4501","beacon-prelude-withdrawals-bound-checked"],["odd-full-up-minus-one","0ea0ab63f79eefbe4e38cddef7f04e0bc7db3048be920fb968934f1b9d5ae8e7","header-pair-refused"],["odd-full-up-plus-one","ee8f72081f9edd99a4bf689fcf99919c3ad4a19b7a64fbbbb8fb25e61047a7d7","header-pair-refused"],["odd-below-exact","087e8c0d4f0175f1681f430c5e3379cefdcc966ae332a5e0457d4737ff37b42b","beacon-prelude-withdrawals-bound-checked"],["odd-below-minus-one","57ebf58c54556c44369a542adff0ebd2fcc1d0bf41467694813a8d964eb9accf","header-pair-refused"],["odd-below-plus-one","5b5be25efefe81946ee22795da719d0e5c13c4297d1d8553e18347fd180b55ea","header-pair-refused"],["odd-above-exact","01dd4c7351ec8126f715d5c52bae7193e8c11bdddeb6803df104bf132e41b0c1","beacon-prelude-withdrawals-bound-checked"],["odd-above-minus-one","25c8a763470b435b57aa8809463fe227949f58c810f0d8bcce5744389d81c9f8","header-pair-refused"],["odd-above-plus-one","cdad786edb9b93597a7935d20f0099427830e438b2e8dcab86f6ed3256ac5ea4","header-pair-refused"],["min-up-exact","b247f1babd5d926bdf5a734143781c03c3bd75843e5f5bc86405d894838177ea","beacon-prelude-withdrawals-bound-checked"],["min-up-minus-one","2b4beb6940448b7ebb5beb7937c6ef4b4671372e9227b1aea66b2a00100ef829","header-pair-refused"],["min-up-plus-one","c74f61b4e8da60055f728aefa35ae3101380449c46c33bd89132840c0ba63b92","header-pair-refused"],["down-round-zero-exact","4a2a22599e0cbabdbc8aa5d31925d5501f170d4e83feddf1e74530753fef2c34","beacon-prelude-withdrawals-bound-checked"],["down-round-zero-minus-one","47bbd9548648ec4d7420eb7027dbf2686a0e0ed0f738ea399083d22179012187","header-pair-refused"],["down-round-zero-plus-one","fdbe8f0ba0c90d5b2c720f43a5281b66f647625b5273a595b270b5a0d83723b2","header-pair-refused"],["down-round-one-exact","91196149b9d86fa2425e76a912a392f5b693fd89563530560bada656d4fb9dc7","beacon-prelude-withdrawals-bound-checked"],["down-round-one-minus-one","1519784dc89bc620827701ee26b04c3695090cdebefd69d1e36fa9f33ac255f8","header-pair-refused"],["down-round-one-plus-one","b36bf5e8626e322d292c82c3da6a76020fe9bb8055ba8ec0c184da1cd2f2bd59","header-pair-refused"],["zero-neutral-exact","14c3f392a9781350aae23ac571ddfeaac8fa4b5c63287a05b24d120092b77365","beacon-prelude-withdrawals-bound-checked"],["zero-neutral-plus-one","4b3cb45d0534c835ffa29557c0227737dcd925c39355568a09282eb138648037","header-pair-refused"],["zero-up-exact","d5b97914bcd1983004d77522b051aa3b11f25a65050d8ef0e25798d61290fe6b","beacon-prelude-withdrawals-bound-checked"],["zero-up-minus-one","add43acb8210373c8e816babf7921d789a96bd1379088996b88d60101c53efe5","header-pair-refused"],["zero-up-plus-one","99ca1cc17d7b50a747f1bedac7f804e0796cfbbe76dd18d935d63b0d86a98c0e","header-pair-refused"],["max-neutral-exact","39e7c92ae6242222ca5aaade61265f59297f207470c7310b12944f04f8f30d21","beacon-prelude-withdrawals-bound-checked"],["max-neutral-minus-one","087cb6c65b44c0dbefebfe4c612c965b6bcb5e6ed2da7fd75d2759bcc833741a","header-pair-refused"],["max-down-exact","206582f391af2640e2ebc8270e3aa8514dd0d99a1e2ceb4aead388cac87b79b8","beacon-prelude-withdrawals-bound-checked"],["max-down-minus-one","eb36b35072bf90475edc96ed608029424874344783d0ceccd51a94d75ab6022b","header-pair-refused"],["max-down-plus-one","d70e7b52e41edf8a91b9533d6e66b97f760fd496e4ccb4c2b9cbfef9bb0d079e","header-pair-refused"],["max-up-overflow-wrap","09ed1c6f660012c6a0cbf86307007b2a0de779fab85f503e74f54f1970853d32","header-pair-refused"],["max-up-overflow-clamp","572f6847dd912ba9058bee84242a1875c57662fb4be8f14955810025dcb3b64d","header-pair-refused"],["large-product-exact","fcf7b618c4295d46a2ec987cf8f6326b884a241b734696756ce226937f7d7397","beacon-prelude-withdrawals-bound-checked"],["large-product-minus-one","f5280774bbb33d50e5108e6e1c69e37ceae3821d188b42314e8abf37de803efa","header-pair-refused"],["large-product-plus-one","7a6e0447eae3741e411f4c47cb45da727e23221885eaf02fdfa329f220c84cdd","header-pair-refused"]] },
  'blob-cap': {generate:blobCapCases,rows:[["zero-exact","d0a77c804a9bc1d5426adfdadbf9a9e022eb68f52ade9687f83cec4ef296e7b7","beacon-prelude-withdrawals-bound-checked"],["zero-plus-one","86ef532c135b3bce7e1d4d018d96bc49d62ed88d07177b431c8fc61de4b8e644","header-pair-refused"],["zero-missing-witness","d0a77c804a9bc1d5426adfdadbf9a9e022eb68f52ade9687f83cec4ef296e7b7","beacon-roots-account-unavailable"],["saturated-exact","24ea0fe2ec8f62c8554fc690fcab0574888f62eb24d4cc1f5591e28da1f62fbe","beacon-prelude-withdrawals-bound-checked"],["saturated-plus-one","504055a858aa57a2aedd49f796e0685c107391ded1631f5c1b056fe92e870c9c","header-pair-refused"],["saturated-missing-witness","24ea0fe2ec8f62c8554fc690fcab0574888f62eb24d4cc1f5591e28da1f62fbe","beacon-roots-account-unavailable"],["exact-target-exact","a0ef166729474b7a29d0d50f7835f44231b076063b6eb97daa0be7344eb5ad87","beacon-prelude-withdrawals-bound-checked"],["exact-target-plus-one","2dc6acaa405722bb35a3a89c7f31ead3cc601b4d93731d88915081d435dd0846","header-pair-refused"],["exact-target-missing-witness","a0ef166729474b7a29d0d50f7835f44231b076063b6eb97daa0be7344eb5ad87","beacon-roots-account-unavailable"],["above-target-exact","b2685082ecf5a23ae6e7d86b0410b2ec23f760db27c403dde048dbc03d9c7fc3","beacon-prelude-withdrawals-bound-checked"],["above-target-minus-one","2a7f106bff2da1e48d1ab1f21ceda272f8b85243e10a72250b5badf7cb730f4d","header-pair-refused"],["above-target-plus-one","a67b8a95daa039585b2e4502c4aa5d992d61784c5c9437248fe68892c9981fdd","header-pair-refused"],["above-target-missing-witness","b2685082ecf5a23ae6e7d86b0410b2ec23f760db27c403dde048dbc03d9c7fc3","beacon-roots-account-unavailable"],["full-parent-exact","29cc8b8486022e51e72a4a2ff7039d68a31e9d24fb5dbf5cf56cbff58a30d450","beacon-prelude-withdrawals-bound-checked"],["full-parent-minus-one","d5c51f94bbbfcd754a1656c1dc3501304e9938bc7a32ba04444432515b653b4b","header-pair-refused"],["full-parent-plus-one","89dca9e5a02a3b8bcd80d505dca4c1f81aa4d3e7ce245c8180606dc62277dbae","header-pair-refused"],["full-parent-missing-witness","29cc8b8486022e51e72a4a2ff7039d68a31e9d24fb5dbf5cf56cbff58a30d450","beacon-roots-account-unavailable"],["cap-minus-one-exact","bbf5b1bf8cdd6a952260502a112c3998f80f775bef7c8e7a6dc23d9222dfeb74","beacon-prelude-withdrawals-bound-checked"],["cap-minus-one-minus-one","d01607cc53f14063dca5decccf539f6d5b0cfa2ab36e1dcd823b796d6ba411e5","header-pair-refused"],["cap-minus-one-plus-one","f281e7add667d2f6be72f32c26cb32689f136bd558a7efca632d6eb07876bfc7","header-pair-refused"],["cap-minus-one-missing-witness","bbf5b1bf8cdd6a952260502a112c3998f80f775bef7c8e7a6dc23d9222dfeb74","beacon-roots-account-unavailable"],["cap-exact","7fff6585d806e357121edcc3f03347eecae7a315ebb1ca94483e7d86ad585bd5","beacon-prelude-withdrawals-bound-checked"],["cap-minus-one","18804bc933d1e2b4d4f436363701a3ddb6b286fed49cd7def89ee326adda5804","header-pair-refused"],["cap-plus-one","74c75f92598f3cbdc51469886f9ae177730deb5720f14c894841b144c24fb383","header-pair-refused"],["cap-missing-witness","7fff6585d806e357121edcc3f03347eecae7a315ebb1ca94483e7d86ad585bd5","beacon-roots-account-unavailable"],["cap-plus-one-exact","e2723c3c5890e65d784c9217ab5ed4ae93fa90b5fc04170aada172f233944fd8","blob-fee-resource-limit"],["cap-plus-one-minus-one","847fec31225db3928a7daa617ec143c33f86b89499c8b997f377f9a34b01d3f8","header-pair-refused"],["cap-plus-one-plus-one","1d68046d94dbd2503b505f8a7b4221e329f59c0742e84dc257f7149329d003d7","header-pair-refused"],["cap-plus-one-missing-witness","e2723c3c5890e65d784c9217ab5ed4ae93fa90b5fc04170aada172f233944fd8","blob-fee-resource-limit"],["reachable-last-exact","ad01553e9d2f33250d7601eea774ecbb80960abadad5620e7ac09a6cd888cb3b","beacon-prelude-withdrawals-bound-checked"],["reachable-last-minus-one","55155574503f0f5bfdd6bca82803ba626aaafe08ff97e003a949427537701a99","header-pair-refused"],["reachable-last-plus-one","8c8017ef25997ed21fab27f307bcafd564eb24997721f5b1355c9f58ddb41653","header-pair-refused"],["reachable-last-missing-witness","ad01553e9d2f33250d7601eea774ecbb80960abadad5620e7ac09a6cd888cb3b","beacon-roots-account-unavailable"],["reachable-first-exact","52b53d4fb7af781fff195c0900de3998d15b728b2693b1e04037c6852917e03f","blob-fee-resource-limit"],["reachable-first-minus-one","f8b1431030b852ae49284977510afd74f43e1ab87e23bcfbe02a9956374e1b6e","header-pair-refused"],["reachable-first-plus-one","babdc22d3964f9a552171a0ec29d736c32fa6f57012184d1d6420ed22d835e6c","header-pair-refused"],["reachable-first-missing-witness","52b53d4fb7af781fff195c0900de3998d15b728b2693b1e04037c6852917e03f","blob-fee-resource-limit"],["u64-overflow-wrap","fe723ace9ab66844d42cd34323374c7055a219235153a8f4342727c97fff6d7a","header-pair-refused"],["u64-overflow-clamp","2c11f8d424045eef7868e8c94b783a013876eff735fdb1e5a9435e4c4dd92026","header-pair-refused"]] },
  'gas-floor': {generate:gasFloorCases,rows:[["4999-4994","b00bfe0261b2bf1a8a5becd2ab2dc7311533a4776f66bcbac2da58753384a810","header-pair-refused"],["4999-4995","2d293f9ccbeba507d8b11f387431d1483db8c27b78f416362adf6b6dd240b238","header-pair-refused"],["4999-4996","dcc5608453c1565f077bfe768c64041f339a532226df8be108bbcbf7b7351d3e","header-pair-refused"],["4999-4999","616e81e5fc619ff2dbb7b2df583b85a144d4907ba6db97aa34567625b6a5bf86","header-pair-refused"],["4999-4999-missing","616e81e5fc619ff2dbb7b2df583b85a144d4907ba6db97aa34567625b6a5bf86","header-pair-refused"],["4999-5002","f539e0a54e68cec2baea38cd42f66d4333f65aef9d60ddb27c1634f590c87438","header-pair-refused"],["4999-5003","907dd49c3409e56523c3b6316fee88d2c2876275ecc03812578e7a1e42e36a8c","header-pair-refused"],["4999-5004","2991b68037536a5e8f57b5f9d72f09c821fabb85d1a46927ea227ef0e26828aa","header-pair-refused"],["4999-5000","d2074d186697736718ad5e5b3a1656ee77f54d3785ffe7a32f2182425ff5eb6d","header-pair-refused"],["5000-4995","c64714987211a19b03bd93831d98a712eae9112f9db37ffd1c9320026e142a1d","header-pair-refused"],["5000-4996","3ad2ca542991051fdbb7e20368d959252f7e354d28dbf0884beabb632c4f92d4","header-pair-refused"],["5000-4997","77513abf481647ab8ef0fe134b6aa7fea6363ad3a95ced4f7879f82a033dfa7f","header-pair-refused"],["5000-5000","37eda532936a80cbc77f6cfa919fb2cff4d9cd39e7aefd6e1db5cd36b14a0fc7","beacon-prelude-withdrawals-bound-checked"],["5000-5000-missing","37eda532936a80cbc77f6cfa919fb2cff4d9cd39e7aefd6e1db5cd36b14a0fc7","beacon-roots-account-unavailable"],["5000-5003","0e89c67745cb5179c81455b9e42f7bdc4604e61bca6619f3fcd4bf42fbc6b736","beacon-prelude-withdrawals-bound-checked"],["5000-5004","4603643f6098add7e39eec7ec6fb8fa73f8211042821da33ef6a9ff73227ed49","header-pair-refused"],["5000-5005","fe8d989f2047347c6605222bb467457d22c9dea0cdc66d6a513475eb83e9f027","header-pair-refused"],["5000-4999","f758c35aa78287828d362c75e32593eb48961ba77262c7d2dff44eb1deb3b9bc","header-pair-refused"],["5001-4996","6a4c7ccb22dd1c5753cf283607116f6db62c2adbb99d91bb08fa7294034e92bb","header-pair-refused"],["5001-4997","923b04c7bc04d10b47e33074f20a23d9f9794ec8def65c1162faa69747917f77","header-pair-refused"],["5001-4998","c0c4c7bdf6c5f988ca4f999777900b70de7d906b56994882bb1db6617ad4b04d","header-pair-refused"],["5001-5001","7dfcd54b64640911cc5e797b35515e6314a39f89d87f071e4bac484761aab787","beacon-prelude-withdrawals-bound-checked"],["5001-5001-missing","7dfcd54b64640911cc5e797b35515e6314a39f89d87f071e4bac484761aab787","beacon-roots-account-unavailable"],["5001-5004","0aa912999bf1ef8b89ffaf2a3f188e5d17b05d0e55316d6aaf0e11f3faf81c2a","beacon-prelude-withdrawals-bound-checked"],["5001-5005","e9d29017b2d06615c6ae68a5889627dc5f4660d5cb0cd20039a3a5409202b9e3","header-pair-refused"],["5001-5006","e7b29f66242a662778a597d6f86c6dc2c9b887d2226038faf778634d730c341d","header-pair-refused"],["5001-4999","99743da282df94ea6c40e37234b7a28d1102b877c045e0bcaa2e82ce0ebe571b","header-pair-refused"],["5001-5000","80293d66b434434887a72e2b668345aea83f95b893ad3ae67349b6e5b72570d1","beacon-prelude-withdrawals-bound-checked"],["5119-5114","bf97d96d5887498b2f95e36314fd3971b27c72ab3c2461b9a35eb54cdb3c1827","header-pair-refused"],["5119-5115","f2069bf6cd46067dd8bf2500e4767bf29da4a89ff9f8aa077ddd974d1f7183e7","header-pair-refused"],["5119-5116","d313f2be15f18f7cc129efcb5582b51686027bec136a0fc1bc07284878ba50c1","beacon-prelude-withdrawals-bound-checked"],["5119-5119","c6e185dd4b0121e7a604cb88812db44849dd64e2f303beaf7aca20cdb2fb5f4b","beacon-prelude-withdrawals-bound-checked"],["5119-5119-missing","c6e185dd4b0121e7a604cb88812db44849dd64e2f303beaf7aca20cdb2fb5f4b","beacon-roots-account-unavailable"],["5119-5122","5918e1fea64fcfbc992de25637a66e2fea7143604c787193015c4f00b7d0a426","beacon-prelude-withdrawals-bound-checked"],["5119-5123","3938314a59353ffb2d4fb8768612be8e0529f68a59f30bdf3855d67386d389f3","header-pair-refused"],["5119-5124","3b0451e4301e7db97138762e1783184a6f3b27c2660dbb9d84671478b0f58ec6","header-pair-refused"],["5119-4999","cc101de9c5dbe3a1d63d24c5edac4534cf92a6e4ca7b8deb7ee548508e121a30","header-pair-refused"],["5119-5000","fefacac566a13306e4605142d8363bffb34493af019124e7f8a74dc2d85ec64c","header-pair-refused"],["5120-5114","cebc182e3b24a16f5f906a1181e5435ad245c2d5c48109ae8ec43be18885b85b","header-pair-refused"],["5120-5115","fe4ef45d0be30cae57e64c1a14b04c3e6d467603f15382866e185fa33037291d","header-pair-refused"],["5120-5116","da387efb72854532f4d617839ff22f5fa72588bfd1b52388749ece4f6421e454","beacon-prelude-withdrawals-bound-checked"],["5120-5120","e59c82fd611f58e08f62e4158c35ac2a13b7d2915b531138d7452667aac7f874","beacon-prelude-withdrawals-bound-checked"],["5120-5120-missing","e59c82fd611f58e08f62e4158c35ac2a13b7d2915b531138d7452667aac7f874","beacon-roots-account-unavailable"],["5120-5124","6c39f7c5e58de1816d029d575fff38f0cd3848ab4d26342be0caae3927b02e89","beacon-prelude-withdrawals-bound-checked"],["5120-5125","be1857b62dab1cf83f21fb4dc6e584f4578334e21576c86450b17904e5aa978b","header-pair-refused"],["5120-5126","d4a639221cc6c16b266565168024157308cdea902b102c43aa9959d32cac7abd","header-pair-refused"],["5120-4999","e0de05460625a027d13bf6f1ed15ec01530fdbb79636e22379f5acaa148d1e1b","header-pair-refused"],["5120-5000","3da6a23677c65d20172450a42bc49810bfc197d0b98c98d21a93f9b544f57dfb","header-pair-refused"],["5121-5115","849134346dcdd2092d19f2bf34cb832aadc7747d1725d0b492a9844e9210452f","header-pair-refused"],["5121-5116","0993b4022ffaef8144423af554ca1309aee595686573dfc8416553164248b36c","header-pair-refused"],["5121-5117","bcd64f6f4b29911c1f4c740fae728ee98d6fc54d7503d615c0d2679c584d11f8","beacon-prelude-withdrawals-bound-checked"],["5121-5121","653044a7e5542330d247ce49d018b77a2ee1e69558d4123658fde03af88483ab","beacon-prelude-withdrawals-bound-checked"],["5121-5121-missing","653044a7e5542330d247ce49d018b77a2ee1e69558d4123658fde03af88483ab","beacon-roots-account-unavailable"],["5121-5125","87f9bbc3a317faba0926ab7045e886d8d5b510243f5a489bf966cf7dda35f19f","beacon-prelude-withdrawals-bound-checked"],["5121-5126","23905a6464cd5a9508a2a8c2e4fddf9399762c0a4844a33c92351648c0f22403","header-pair-refused"],["5121-5127","53e259cb4ad0181455ec82b28d20947a758a2cc0653459941ef0b2695985392d","header-pair-refused"],["5121-4999","b5e340732ae848c61475e3609f40291b55844349daa440d1575b4cca9dd5ff0d","header-pair-refused"],["5121-5000","7ab9fa66593709cd192f322c6bdaa5eeb69d621b11fc6e7175d36250633e8c78","header-pair-refused"],["6143-6137","9a0ed5fa22a048f7f2304624846d3b5d1226d1a1bfad6f7fb8568b3d60e758a6","header-pair-refused"],["6143-6138","fcedf942c29d5d56023ef1b74abbea78536ecf0de763e175e42a2826e44ee671","header-pair-refused"],["6143-6139","ac7ca53bbeb16e90bc03f836d1e9fbac8d18428614f160adf79f2bb329d6b632","beacon-prelude-withdrawals-bound-checked"],["6143-6143","e6eaf0ce42e2d637714d4411a39c84169a9c9d6b79463e7b29024ba082568a82","beacon-prelude-withdrawals-bound-checked"],["6143-6143-missing","e6eaf0ce42e2d637714d4411a39c84169a9c9d6b79463e7b29024ba082568a82","beacon-roots-account-unavailable"],["6143-6147","f051af5bbab85da4607f2e797f1fbe83f588e0010f36d5f2cc17e7ae47c35edb","beacon-prelude-withdrawals-bound-checked"],["6143-6148","79d186c3c9efd9f12cfe0fb3b90809eb2c1d4a0cdf6b905dd2782880860c13cd","header-pair-refused"],["6143-6149","b64c215513649f11326da809fe2a2a7bc51678197b0cf80f4923bcad6a043c9c","header-pair-refused"],["6143-4999","f24f19f87586192c54102e526847efc06c4d9424375bcff56ab0e83dae6ddbd7","header-pair-refused"],["6143-5000","235b625bc4dedc7ccf008afe242fd7a4ac76a16dbb307ca2c9aed6243c79f1e3","header-pair-refused"],["6144-6137","f7fc64e54a67a18947fb24bfbbc1aa9438614e03bcdf032a49a58ef96aca3267","header-pair-refused"],["6144-6138","3e20c40c8e1c9c96e4d91fb97a174c96bea1ca9f33dec70d31049e7d64925a9a","header-pair-refused"],["6144-6139","9acc0384c4f7e55a66c6aa22a214b08e5add4fba320a3b80f259439fa7a77cae","beacon-prelude-withdrawals-bound-checked"],["6144-6144","69543c9fe65fe8ebff386eb567aa031db770bd0fd5365cbd7d1813038493b972","beacon-prelude-withdrawals-bound-checked"],["6144-6144-missing","69543c9fe65fe8ebff386eb567aa031db770bd0fd5365cbd7d1813038493b972","beacon-roots-account-unavailable"],["6144-6149","6105a82907f8b2ba294074bb88958d0dc010871e746cee692518eeb6a34dbc3d","beacon-prelude-withdrawals-bound-checked"],["6144-6150","00a64090256371024cc3419a09bcfe1e8d0eee7efe6dcda0efe0f2472cd70b60","header-pair-refused"],["6144-6151","cc724f54edf421f0f93cb2988b33371c93e838ee82027a92a07f265d6a21d083","header-pair-refused"],["6144-4999","2bb29e32c77caa3bf5c8209e3ce790f162161fdb9d4c82ad2de26a4efc689855","header-pair-refused"],["6144-5000","0b77da0f6d100a5d573d95687a700461b01b7757686c0fea20e5e12d1917f682","header-pair-refused"],["6145-6138","9c33a2e56c10b5ea377071b6830ffddb468b4a05b17c6642fb79b91fe730eb63","header-pair-refused"],["6145-6139","20d42c0a3a1d01e8e06d14aa7d06f99efd41fbdeba1c33fd10d0f9ebc5f78c25","header-pair-refused"],["6145-6140","b624347f60b749af67d60e01e3ba1a9a50dcfbd59738b03a9668055ba4bd29ec","beacon-prelude-withdrawals-bound-checked"],["6145-6145","2a26a6daf8761775d2f483917a8d8d7d2300d3ff727321339deddef4cd3a1308","beacon-prelude-withdrawals-bound-checked"],["6145-6145-missing","2a26a6daf8761775d2f483917a8d8d7d2300d3ff727321339deddef4cd3a1308","beacon-roots-account-unavailable"],["6145-6150","e2dbf324d0edf760bfa76c5ac069ec8ae2d5d9792ee891a9cffec31bcc21f163","beacon-prelude-withdrawals-bound-checked"],["6145-6151","c1fac111427f774bdaf5cdc17b9f4eb76b378a9f8e70e2d9570035e2e5d371f7","header-pair-refused"],["6145-6152","dd426e726a753d64ae53e0112c474eb36866164033009a526c0c2645dd314293","header-pair-refused"],["6145-4999","e6da35e58e0c37345c08d33b4ea163197b0154c23127efa741a6f91b6cf5f5db","header-pair-refused"],["6145-5000","104cc52524e5a0abc39837aadb0c277438b5902647dfc61aefbcfd2a6befd74a","header-pair-refused"]] }
};
function boundaryCases(mode,source){
  const suite=boundarySuites[mode], result=suite.generate(source), rows=result.cases.map(c=>[c.id,c.request.blockHash,c.expected.reason??c.expected.status]);
  check(JSON.stringify(rows)===JSON.stringify(suite.rows),mode+' published inventory');
  return result.cases;
}

function replayBlobCases(source){
 const base=blobCapCases(source).cases,cases=[],g=131072n,target=3n*g;
 const test=(b,m)=>{check(b,m);assertions++};let assertions=0;
 const wrap=q=>({blockRlp:q.blockRlp,blockHash:q.blockHash,accounts:q.accounts,transactionFuels:q.transactionFuels});
 for(const c of base){
  const q=c.request,row=wrap(q),request={schemaVersion:9,parentHeaderRlp:q.parentHeaderRlp,expectedParentHash:q.expectedParentHash,blocks:[row]};
  const valid=c.expected.status==='beacon-prelude-withdrawals-bound-checked';
  const expected=valid?{status:'replay-checked',blocks:1,lastBlockHash:q.blockHash,stateRoot:c.expected.stateRoot}:{status:'replay-refused',index:0,failure:c.expected};
  cases.push({id:'single-'+c.id,request,expected});
  if(!valid){
   cases.push({id:'before-transport-'+c.id,request:{...request,blocks:[row,{...row,transactionFuels:Array(257).fill('1')}]},expected});
   continue;
  }
  let p=decodeRlp(q.blockRlp)[0],next=p.slice();
  const excess=number(p[18]),fee=number(p[15]);
  next[0]=q.blockHash;next[8]=nat(number(p[8])+1n);next[11]=nat(number(p[11])+12n);
  next[15]=nat(fee-fee/8n);next[18]=nat(excess>target?excess-target:0n);
  const cw=header(next),hash=keccak(cw),wire=rlp(cw+'c0c0c0',true);
  const second={blockRlp:wire,blockHash:hash,accounts:q.accounts,transactionFuels:[]};
  test(keccak(header(p))===q.blockHash,'previous checked hash');
  test(next[3]===p[3]&&next[3]===keccak(q.accounts[0].accountProof[0]),'state continuity');
  test(number(next[18])<=excess&&number(next[15])===fee-fee/8n,'empty successor fee recurrence');
  test(decodeRlp(wire)[0].every((v,i)=>v===next[i]),'successor serialization');
  cases.push({id:'two-'+c.id,request:{...request,blocks:[row,second]},expected:{status:'replay-checked',blocks:2,lastBlockHash:hash,stateRoot:next[3]}});
  cases.push({id:'missing-second-'+c.id,request:{...request,blocks:[row,{...second,accounts:[]}]},expected:{status:'replay-refused',index:1,failure:{status:'indeterminate',index:null,reason:'beacon-roots-account-unavailable'}}});
 }
 test(new Set(cases.map(c=>c.id)).size===cases.length,'unique IDs');
 return {cases,assertions};
}
function checkedReplayBlobCases(source){
  const {cases}=replayBlobCases(source);
  check(cases.length===86,'replay blob inventory count');
  check(keccak(Array.from(JSON.stringify(cases.map(c=>[c.id,c.request,c.expected])),c=>c.charCodeAt(0).toString(16).padStart(2,'0')).join(''))==='188f928dcb66afec262b337c8c1baaabb875ed1816aa428f9231ad7237fd2a52','replay blob pinned request and outcome inventory');
  let obsolete=0;
  for(const c of cases.filter(c=>c.expected.failure?.reason==='blob-fee-resource-limit')){
    let rejected=false;
    try{checkReplayProcess(c,{status:0,signal:null,stdout:JSON.stringify({...c.expected,failure:{...c.expected.failure,reason:'header-pair-refused'}})});}catch{rejected=true;}
    check(rejected,c.id+' obsolete collapsed reason');obsolete++;
  }
  check(obsolete===8,'resource refusal inventory');
  return cases;
}

function replayLengthCases(source){
  const q=blobCapCases(source).cases.find(c=>c.id==='zero-exact').request;
  const cases=[],blocks=[],hashes=[];let assertions=0;
  const test=(b,m)=>{check(b,m);assertions++};
  let p=decodeRlp(q.parentHeaderRlp),child=decodeRlp(q.blockRlp)[0];
  const state=p[3],empty=keccak('80'),target=393216n;
  test(keccak(q.accounts[0].accountProof[0])===state,'absence commitment');
  for(let i=0;i<18;i++){
    if(i>0){
      child=p.slice();child[0]=hashes[i-1];child[8]=nat(number(p[8])+1n);
      child[11]=nat(number(p[11])+12n);const fee=number(p[15]);
      child[15]=nat(fee-fee/8n);
      const x=number(p[18])+number(p[17]);child[18]=nat(x>target?x-target:0n);
    }
    const wire=header(child),hash=keccak(wire),blockRlp=rlp(wire+'c0c0c0',true);
    test(child[0]===keccak(header(p)),'parent link');
    test(child[3]===state&&[4,5,16].every(j=>child[j]===empty),'state and empty commitments');
    test(number(child[8])===number(p[8])+1n&&number(child[11])>number(p[11]),'number/time');
    const l=number(p[9]),u=number(p[10]),b=number(p[15]),t=l/2n;
    const delta=b*(u>=t?u-t:t-u)/(8n*t);
    test(number(child[15])===(u>t?b+(delta||1n):u<t?b-delta:b),'fee');
    const x=number(p[17])+number(p[18]);
    test(number(child[18])===(x>target?x-target:0n)&&number(child[17])===0n,'blob recurrence');
    test(decodeRlp(blockRlp)[0].every((v,j)=>v===child[j]),'serialized header');
    if(i===0)test(hash===q.blockHash&&blockRlp===q.blockRlp,'first block preserved');
    blocks.push({blockHash:hash,blockRlp,accounts:q.accounts,transactionFuels:[]});hashes.push(hash);p=child;
  }
  const req={schemaVersion:9,parentHeaderRlp:q.parentHeaderRlp,expectedParentHash:q.expectedParentHash};
  const put=(id,rows,expected,extra={})=>cases.push({id,request:{...req,...extra,blocks:rows},expected});
  const cap={status:'indeterminate',reason:'replay-resource-limit'};
  const missing=i=>({status:'replay-refused',index:i,failure:{status:'indeterminate',index:null,reason:'beacon-roots-account-unavailable'}});
  const transport=i=>({status:'replay-input-refused',index:i,failure:{status:'indeterminate',reason:'transaction-list-resource-limit'}});
  const bad=(i,kind)=>blocks.map((b,j)=>j!==i?b:kind==='missing'?{...b,accounts:[]}:{...b,transactionFuels:Array(257).fill('1')}).slice(0,16);
  put('empty',[],{status:'replay-input-refused',reason:'empty-replay'});
  for(let n=1;n<=16;n++)put('prefix-'+n,blocks.slice(0,n),{status:'replay-checked',blocks:n,lastBlockHash:hashes[n-1],stateRoot:state});
  put('over-17',blocks.slice(0,17),cap);
  put('over-18',blocks,cap);
  put('over-malformed-first',[{},...blocks.slice(1,17)],cap);
  put('over-invalid-parent',blocks.slice(0,17),cap,{parentHeaderRlp:'not-hex'});
  for(let i=0;i<16;i++){
    put('missing-'+i,bad(i,'missing'),missing(i));
    put('transport-'+i,bad(i,'transport'),transport(i));
    if(i<15){
      const a=bad(i,'missing');a[i+1]={...a[i+1],transactionFuels:Array(257).fill('1')};
      put('missing-before-transport-'+i,a,missing(i));
      const z=bad(i,'transport');z[i+1]={...z[i+1],accounts:[]};
      put('transport-before-missing-'+i,z,transport(i));
    }
  }
  test(new Set(cases.map(c=>c.id)).size===cases.length,'unique IDs');
  test(new Set(hashes).size===18,'unique blocks');
  return {cases,assertions};
}
function checkedReplayLengthCases(source){
  const {cases}=replayLengthCases(source);
  check(cases.length===83,'replay length inventory count');
  check(keccak(Array.from(JSON.stringify(cases.map(c=>[c.id,c.request,c.expected])),c=>c.charCodeAt(0).toString(16).padStart(2,'0')).join(''))==='7bffa7fe834eed8c7b90a299ad834823bb2645761161c8da8d7a19e6f18866a3','replay length pinned request and outcome inventory');
  return cases;
}

function replayDigestCases(source){
  const base=checkedReplayLengthCases(source).find(c=>c.id==='prefix-16').request;
  const cases=[];let assertions=0;
  const test=(v,m)=>{check(v,m);assertions++};
  const flip=h=>(parseInt(h.slice(0,2),16)^1).toString(16).padStart(2,'0')+h.slice(2);
  const wrap=(index,status,reason)=>({status:'replay-refused',index,failure:{status,reason}});
  const transport=index=>({status:'replay-input-refused',index,failure:{status:'indeterminate',reason:'transaction-list-resource-limit'}});
  const put=(id,blocks,expected,extra={})=>cases.push({id,request:{...base,...extra,blocks},expected});
  const edit=(i,fields,n=i+1)=>base.blocks.slice(0,n).map((b,j)=>i===j?{...b,...fields}:b);
  let previous=keccak(base.parentHeaderRlp);
  test(previous===base.expectedParentHash,'parent anchor');
  for(let i=0;i<16;i++){
    const b=base.blocks[i],fields=decodeRlp(b.blockRlp)[0],digest=keccak(header(fields));
    test(digest===b.blockHash&&digest.length===64,'checked child digest');
    test(fields[0]===previous,'checked parent link');
    const wrong=flip(digest);
    test(wrong.length===64&&wrong!==digest,'wrong 32-byte digest');
    for(const [kind,value,reason] of [['wrong',wrong,'hashMismatch'],['short',digest.slice(2),'hashWidth'],['long',digest+'00','hashWidth']]){
      test(value!==digest&&((kind==='wrong')===(value.length===64)),'mutation width');
      put(kind+'-'+i,edit(i,{blockHash:value}),wrap(i,'block-hash-refused',reason));
    }
    if(i<15){
      const a=edit(i,{blockHash:wrong},i+2);a[i+1]={...a[i+1],transactionFuels:Array(257).fill('1')};
      put('digest-before-transport-'+i,a,wrap(i,'block-hash-refused','hashMismatch'));
      const z=edit(i,{transactionFuels:Array(257).fill('1')},i+2);z[i+1]={...z[i+1],blockHash:flip(z[i+1].blockHash)};
      put('transport-before-digest-'+i,z,transport(i));
    }
    previous=digest;
  }
  for(const [kind,anchor,reason] of [['wrong',flip(base.expectedParentHash),'parentHashMismatch'],['short',base.expectedParentHash.slice(2),'parentHashWidth']]){
    put('initial-anchor-'+kind,base.blocks.slice(0,1),wrap(0,'parent-anchor-refused',reason),{expectedParentHash:anchor});
    put('anchor-before-child-'+kind,edit(0,{blockHash:flip(base.blocks[0].blockHash)}),wrap(0,'parent-anchor-refused',reason),{expectedParentHash:anchor});
  }
  test(new Set(cases.map(c=>c.id)).size===cases.length,'unique ids');
  return {cases,assertions};
}

function checkedReplayDigestCases(source){
  const {cases}=replayDigestCases(source);
  check(cases.length===82,'replay digest inventory count');
  check(keccak(Array.from(JSON.stringify(cases.map(c=>[c.id,c.request,c.expected])),c=>c.charCodeAt(0).toString(16).padStart(2,'0')).join(''))==='c65b062b60285405864492abba8beba65a6656912ebb2a85ed6b6e4fb424a497','replay digest pinned request and outcome inventory');
  return cases;
}


function replayWireCases(source){
  const base=checkedReplayLengthCases(source).find(c=>c.id==='prefix-16').request;
  const cases=[];let assertions=0;
  const test=(ok,msg)=>{check(ok,msg);assertions++};
  const put=(id,blocks,expected)=>cases.push({id,request:{...base,blocks},expected});
  const edit=(i,fields,n=i+1)=>base.blocks.slice(0,n).map((b,j)=>i===j?{...b,...fields}:b);
  const refused=(index,reason)=>({status:'replay-refused',index,failure:{status:'block-wire-refused',reason:'block-wire-rlp:'+reason}});
  const transport=index=>({status:'replay-input-refused',index,failure:{status:'indeterminate',reason:'transaction-list-resource-limit'}});
  const flip=h=>(parseInt(h.slice(0,2),16)^1).toString(16).padStart(2,'0')+h.slice(2);
  let previous=keccak(base.parentHeaderRlp);
  test(previous===base.expectedParentHash,'parent anchor');
  for(let i=0;i<16;i++){
    const b=base.blocks[i],row=decodeRlp(b.blockRlp),[fields,txs,ommers,ws]=row;
    test(row.length===4&&[fields,txs,ommers,ws].every(Array.isArray),'four list members');
    test(fields[0]===previous&&keccak(encodeRlp(fields))===b.blockHash,'header and link');
    test(ommers.length===0&&txs.length===0&&ws.length===0,'empty valid body');
    const arity=encodeRlp([fields,txs,ommers]),member=encodeRlp([fields,'',ommers,ws]);
    const uncle=encodeRlp([fields,txs,[fields],ws]);
    test(decodeRlp(arity).length===3,'arity mutation');
    test(decodeRlp(member)[1]==='','non-list mutation');
    test(decodeRlp(uncle)[2].length===1,'ommer mutation');
    for(const [kind,raw,reason] of [
      ['trailing',b.blockRlp+'00','trailing bytes'],
      ['scalar','80','expected list'],
      ['arity',arity,'arity'],
      ['member',member,'expected list members'],
      ['ommers',uncle,'nonempty ommers']]){
      test(raw!==b.blockRlp&&/^(?:[0-9a-f]{2})+$/.test(raw),'changed wire bytes');
      put(kind+'-'+i,edit(i,{blockRlp:raw}),refused(i,reason));
    }
    put('wire-before-digest-'+i,edit(i,{blockRlp:uncle,blockHash:flip(b.blockHash)}),refused(i,'nonempty ommers'));
    if(i<15){
      const a=edit(i,{blockRlp:uncle},i+2);a[i+1]={...a[i+1],transactionFuels:Array(257).fill('1')};
      put('wire-before-transport-'+i,a,refused(i,'nonempty ommers'));
      const z=edit(i,{transactionFuels:Array(257).fill('1')},i+2);z[i+1]={...z[i+1],blockRlp:'80'};
      put('transport-before-wire-'+i,z,transport(i));
    }
    previous=b.blockHash;
  }
  test(new Set(cases.map(c=>c.id)).size===cases.length,'unique case IDs');
  return {cases,assertions};
}
function checkedReplayWireCases(source){
  const {cases}=replayWireCases(source);
  check(cases.length===126,'replay wire inventory count');
  check(keccak(Array.from(JSON.stringify(cases.map(c=>[c.id,c.request,c.expected])),c=>c.charCodeAt(0).toString(16).padStart(2,'0')).join(''))==='26be8152589ebd87c2743f0b0467210890904966dec422451334aa7f49aac641','replay wire pinned request and outcome inventory');
  return cases;
}


/* Independent split-admission tests on the existing serialized CLI, not a
   new runtime resume interface. A suffix is re-anchored to the exact prefix
   header and digest; the native prefix verdict must match both commitments. */
function replaySplitCases(source){
  const cases=[];let assertions=0;
  const test=(ok,msg)=>{check(ok,msg);assertions++};
  const flip=h=>(parseInt(h.slice(0,2),16)^1).toString(16).padStart(2,'0')+h.slice(2);
  const wrap=(status,reason)=>({status:'replay-refused',index:0,failure:{status,reason}});
  for(const [kind,whole] of [
    ['empty16',checkedReplayLengthCases(source).find(c=>c.id==='prefix-16')],
    ['signed3',makeReplayCases(source).find(c=>c.id==='prefix-3')]]){
    const q=whole.request, rows=q.blocks;
    test(rows.length===(kind==='empty16'?16:3),'split chain length');
    test(whole.expected.status==='replay-checked'&&whole.expected.blocks===rows.length,'whole result');
    const fields=rows.map(b=>decodeRlp(b.blockRlp)[0]), wires=fields.map(header);
    let prev=q.expectedParentHash;
    test(keccak(q.parentHeaderRlp)===prev,'initial anchor');
    for(let i=0;i<rows.length;i++){
      test(fields[i][0]===prev&&keccak(wires[i])===rows[i].blockHash,'split header chain');
      prev=rows[i].blockHash;
    }
    test(prev===whole.expected.lastBlockHash&&fields.at(-1)[3]===whole.expected.stateRoot,'whole commitment');
    if(kind==='signed3')test(fields[0][3]!==decodeRlp(q.parentHeaderRlp)[3],'signed transition changes root');
    for(let n=1;n<rows.length;n++){
      const id=kind+'-'+n, p=rows[n-1], parentHeaderRlp=wires[n-1];
      const prefix={status:'replay-checked',blocks:n,lastBlockHash:p.blockHash,stateRoot:fields[n-1][3]};
      const suffix={...q,parentHeaderRlp,expectedParentHash:prefix.lastBlockHash,blocks:rows.slice(n)};
      const expected={...whole.expected,blocks:rows.length-n};
      const put=(name,request,expected)=>cases.push({id:id+'-'+name,request,expected});
      const edit=change=>({...suffix,blocks:[{...suffix.blocks[0],...change},...suffix.blocks.slice(1)]});
      test(keccak(parentHeaderRlp)===prefix.lastBlockHash&&fields[n][0]===prefix.lastBlockHash,'split link');
      test(decodeRlp(parentHeaderRlp)[3]===prefix.stateRoot,'split state commitment');
      test(n+suffix.blocks.length===rows.length&&suffix.blocks.length>0,'complete coverage');
      put('prefix',{...q,blocks:rows.slice(0,n)},prefix);
      put('suffix',suffix,expected);
      put('wrong-anchor',{...suffix,expectedParentHash:flip(prefix.lastBlockHash)},wrap('parent-anchor-refused','parentHashMismatch'));
      put('wrong-child',edit({blockHash:flip(rows[n].blockHash)}),wrap('block-hash-refused','hashMismatch'));
      put('wrong-wire',edit({blockRlp:'80'}),wrap('block-wire-refused','block-wire-rlp:expected list'));
    }
  }
  test(new Set(cases.map(c=>c.id)).size===cases.length,'unique split IDs');
  return {cases,assertions};
}
function checkedReplaySplitCases(source){
  const {cases}=replaySplitCases(source);
  check(cases.length===85,'replay split inventory count');
  check(keccak(Array.from(JSON.stringify(cases.map(c=>[c.id,c.request,c.expected])),c=>c.charCodeAt(0).toString(16).padStart(2,'0')).join(''))==='cff97966170fd5d1a74a44b8b50a0d9b421e97683fdbd13fe96762a004f78c82','replay split pinned request and outcome inventory');
  return cases;
}

// Node driver. Fixture must be from the pinned source, not an unrecorded copy.
const args=process.argv.slice(2);
const pos=args[0]==='--pos-selftest'||args[0]==='--pos-native';
const fee=args[0]==='--fee-selftest'||args[0]==='--fee-native';
const replayBlob=args[0]==='--replay-blob-selftest'||args[0]==='--replay-blob-native';
const replayLength=args[0]==='--replay-length-selftest'||args[0]==='--replay-length-native';
const replayDigest=args[0]==='--replay-digest-selftest'||args[0]==='--replay-digest-native';
const replayWire=args[0]==='--replay-wire-selftest'||args[0]==='--replay-wire-native';
const replaySplit=args[0]==='--replay-split-selftest'||args[0]==='--replay-split-native';
const replay=replaySplit||replayWire||replayDigest||replayLength||replayBlob||args[0]==='--replay-selftest'||args[0]==='--replay-native';
const boundary=Object.keys(boundarySuites).find(mode=>args[0]==='--'+mode+'-selftest'||args[0]==='--'+mode+'-native');
const native=args[0]==='--native'||args[0]==='--pos-native'||args[0]==='--fee-native'||args[0]==='--replay-native'||args[0]==='--replay-blob-native'||args[0]==='--replay-length-native'||args[0]==='--replay-digest-native'||args[0]==='--replay-wire-native'||args[0]==='--replay-split-native'||(boundary!==undefined&&args[0]==='--'+boundary+'-native');
check(((args[0]==='--selftest'||args[0]==='--pos-selftest'||args[0]==='--fee-selftest'||args[0]==='--replay-selftest'||args[0]==='--replay-blob-selftest'||args[0]==='--replay-length-selftest'||args[0]==='--replay-digest-selftest'||args[0]==='--replay-wire-selftest'||args[0]==='--replay-split-selftest'||(boundary!==undefined&&args[0]==='--'+boundary+'-selftest'))&&args.length===2)||(native&&args.length===5),
  'usage: --selftest/--pos-selftest/--fee-selftest/--replay-selftest/--replay-blob-selftest/--replay-length-selftest/--replay-digest-selftest/--replay-wire-selftest/--replay-split-selftest/--empty-fee-selftest/--blob-cap-selftest/--gas-floor-selftest FIXTURE or --native/--pos-native/--fee-native/--replay-native/--replay-blob-native/--replay-length-native/--replay-digest-native/--replay-wire-native/--replay-split-native/--empty-fee-native/--blob-cap-native/--gas-floor-native FIXTURE BINARY BINARY_SHA256 SOURCE_HEAD');
const input=readFileSync(args[1]);
const blob=createHash('sha1').update('blob '+input.length+'\0').update(input).digest('hex');
check(blob===fixtureBlob,'fixture source blob mismatch');
const cases=replaySplit?checkedReplaySplitCases(input.toString('utf8')):replayWire?checkedReplayWireCases(input.toString('utf8')):replayDigest?checkedReplayDigestCases(input.toString('utf8')):replayLength?checkedReplayLengthCases(input.toString('utf8')):replayBlob?checkedReplayBlobCases(input.toString('utf8')):boundary?boundaryCases(boundary,input.toString('utf8')):(replay?makeReplayCases:fee?makeFeeCases:pos?makePosCases:makeCases)(input.toString('utf8'));
console.log(JSON.stringify({fixtureBlob:blob,...(replay||boundary?replaySelftest(cases):selftest(cases))}));
if(native){
  const binary=resolve(args[2]);
  check(/^[a-f0-9]{64}$/.test(args[3])&&/^[a-f0-9]{40}$/.test(args[4]),'binary/source pins');
  const digest=createHash('sha256').update(readFileSync(binary)).digest('hex');
  check(digest===args[3],'binary digest mismatch');
  console.log(JSON.stringify({binarySha256:digest,claimedSourceHead:args[4],sourceAssociation:'caller supplied; validate independent build record'}));
  const dir=mkdtempSync(join(tmpdir(),'cancun-gas-regression-')),path=join(dir,'request.json');
  let count=0,failures=[];
  try {
    for(const c of cases){
      writeFileSync(path,JSON.stringify(c.request));
      const p=spawnSync(binary,['--dangerously-enable-unverified-keccak','--dangerously-enable-unverified-secp256k1',replay?'--replay-cancun-blocks':'--full-cancun-block',path],
        {encoding:'utf8',timeout:240000,killSignal:'SIGKILL',maxBuffer:33554432});
      try{(replay||boundary?checkReplayProcess:checkProcess)(c,p);count++;console.log(JSON.stringify({nativePassed:c.id}));}
      catch(e){failures.push(c.id);console.error(JSON.stringify({nativeFailed:c.id,error:String(e),status:p.status,stdout:p.stdout}));}
    }
  } finally {rmSync(dir,{recursive:true,force:true});}
  console.log(JSON.stringify({nativePassed:count,nativeExpected:cases.length,failures,binarySha256:digest,claimedSourceHead:args[4]}));
  check(failures.length===0,'native regression failed');
}
