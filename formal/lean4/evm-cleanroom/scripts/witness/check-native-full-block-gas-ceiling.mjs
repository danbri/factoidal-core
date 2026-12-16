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
  row('excess-resource-refusal',[[18,64n*3338477n+1n]],[[18,64n*3338477n+1n]],pairRefused);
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

// Node driver. Fixture must be from the pinned source, not an unrecorded copy.
const args=process.argv.slice(2);
const pos=args[0]==='--pos-selftest'||args[0]==='--pos-native';
const fee=args[0]==='--fee-selftest'||args[0]==='--fee-native';
const replay=args[0]==='--replay-selftest'||args[0]==='--replay-native';
const native=args[0]==='--native'||args[0]==='--pos-native'||args[0]==='--fee-native'||args[0]==='--replay-native';
check(((args[0]==='--selftest'||args[0]==='--pos-selftest'||args[0]==='--fee-selftest'||args[0]==='--replay-selftest')&&args.length===2)||(native&&args.length===5),
  'usage: --selftest/--pos-selftest/--fee-selftest/--replay-selftest FIXTURE or --native/--pos-native/--fee-native/--replay-native FIXTURE BINARY BINARY_SHA256 SOURCE_HEAD');
const input=readFileSync(args[1]);
const blob=createHash('sha1').update('blob '+input.length+'\0').update(input).digest('hex');
check(blob===fixtureBlob,'fixture source blob mismatch');
const cases=(replay?makeReplayCases:fee?makeFeeCases:pos?makePosCases:makeCases)(input.toString('utf8'));
console.log(JSON.stringify({fixtureBlob:blob,...(replay?replaySelftest(cases):selftest(cases))}));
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
      try{(replay?checkReplayProcess:checkProcess)(c,p);count++;console.log(JSON.stringify({nativePassed:c.id}));}
      catch(e){failures.push(c.id);console.error(JSON.stringify({nativeFailed:c.id,error:String(e),status:p.status,stdout:p.stdout}));}
    }
  } finally {rmSync(dir,{recursive:true,force:true});}
  console.log(JSON.stringify({nativePassed:count,nativeExpected:cases.length,failures,binarySha256:digest,claimedSourceHead:args[4]}));
  check(failures.length===0,'native regression failed');
}
