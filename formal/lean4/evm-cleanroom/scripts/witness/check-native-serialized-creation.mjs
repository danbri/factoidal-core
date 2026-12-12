import {readFileSync,writeFileSync,mkdtempSync,rmSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {tmpdir} from 'node:os';
import {join,resolve} from 'node:path';
import {createHash} from 'node:crypto';
// Synthetic test fixtures only; no private key, wallet or network calls.
const f3={"schemaVersion":3,"parentHeader":["0000000000000000000000000000000000000000000000000000000000000000","1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347","00000000000000000000000000000000000000c4","2f27d9a90feb130313d7fb16c342e27026e451eb316cbaf60089962459cf34ce","0000000000000000000000000000000000000000000000000000000000000000","0000000000000000000000000000000000000000000000000000000000000000","00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000","","01298be0","01c9c380","e4e1c0","65f1b0bb","","0000000000000000000000000000000000000000000000000000000000000009","0000000000000000","02","56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421","060000","","0000000000000000000000000000000000000000000000000000000000000000"],"childHeader":["d40c7d8470efea18ce5d4fbd8c76b68558ea49416059823a3d5f926e2a7190a0","1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347","00000000000000000000000000000000000000c4","e523bc92c9fc04ec27587b19c5f00342fc0918864a61ed0e3cac78d37641ba54","a158ccd2512b526b295c0645278e9fec1d398230906b0898c56a8358d30793e0","c7cc07f190556cecc010fc21fbd7093038aefd729c0b56056357f6e3adb9e308","00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000","","01298be1","01c9c380","01270c","65f1b0bc","","0000000000000000000000000000000000000000000000000000000000000009","0000000000000000","02","56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421","","","0000000000000000000000000000000000000000000000000000000000000000"],"accounts":[{"address":"940783745857833968902037287552246622276777279104","codeHex":"","accountProof":["f8718080a08b4e993ed753aedfa7950205ffaa48541500df0ce2b77fc69f37db4da212730f8080808080808080a0e267cb346f1e13e254c81ca152040c67272840f73283d59a3e33e7677f43decba08af0dc355631bc76bd0242daf0c1390e492fd53ddb91a6417d30c4a729268a9280808080","f870a03cf0eea6ddb94240ff5e6e9d7147b1aae513fdca5f4c12f58fe97d92ac1ca959b84df84b8087038d7ea4c68000a056e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421a0c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"],"storage":[]},{"address":"196","codeHex":"","accountProof":["f8718080a08b4e993ed753aedfa7950205ffaa48541500df0ce2b77fc69f37db4da212730f8080808080808080a0e267cb346f1e13e254c81ca152040c67272840f73283d59a3e33e7677f43decba08af0dc355631bc76bd0242daf0c1390e492fd53ddb91a6417d30c4a729268a9280808080","f869a037dd5ab81d775d5c8b283ddf787bc88c61e766b7b418c0d6375683f59fe6e5a9b846f844010ba056e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421a0c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"],"storage":[]},{"address":"895781367344139740303678110969552504638699019845","codeHex":"","accountProof":["f8718080a08b4e993ed753aedfa7950205ffaa48541500df0ce2b77fc69f37db4da212730f8080808080808080a0e267cb346f1e13e254c81ca152040c67272840f73283d59a3e33e7677f43decba08af0dc355631bc76bd0242daf0c1390e492fd53ddb91a6417d30c4a729268a9280808080"],"storage":[]},{"address":"339909022928299415537769066420252604268194818","codeHex":"","accountProof":["f8718080a08b4e993ed753aedfa7950205ffaa48541500df0ce2b77fc69f37db4da212730f8080808080808080a0e267cb346f1e13e254c81ca152040c67272840f73283d59a3e33e7677f43decba08af0dc355631bc76bd0242daf0c1390e492fd53ddb91a6417d30c4a729268a9280808080"],"storage":[]}],"transactions":[{"rawHex":"02f85c01800103830186a080808d602a60025560015f5360015ff3c001a06c0cc511fcc3fa0873ef4a7a65c9bc223745df8c6d455a78470ec67dc5056452a0775759589449efe90ba49854a93c0dd0146a8fe002010d96e7f647f877b2a95d","fuel":"1000"}],"expectedParentHash":"d40c7d8470efea18ce5d4fbd8c76b68558ea49416059823a3d5f926e2a7190a0","blockHash":"09504385ac4662050406c45cfb2309987982846c583032cd337e18043de8d498","withdrawals":[]};
const f7={"schemaVersion":7,"parentHeaderRlp":"f90244a00000000000000000000000000000000000000000000000000000000000000000a01dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d493479400000000000000000000000000000000000000c4a02f27d9a90feb130313d7fb16c342e27026e451eb316cbaf60089962459cf34cea00000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000b9010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808401298be08401c9c38083e4e1c08465f1b0bb80a0000000000000000000000000000000000000000000000000000000000000000988000000000000000002a056e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b4218306000080a00000000000000000000000000000000000000000000000000000000000000000","blockRlp":"f902a9f90241a0d40c7d8470efea18ce5d4fbd8c76b68558ea49416059823a3d5f926e2a7190a0a01dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d493479400000000000000000000000000000000000000c4a0e523bc92c9fc04ec27587b19c5f00342fc0918864a61ed0e3cac78d37641ba54a0a158ccd2512b526b295c0645278e9fec1d398230906b0898c56a8358d30793e0a0c7cc07f190556cecc010fc21fbd7093038aefd729c0b56056357f6e3adb9e308b9010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808401298be18401c9c3808301270c8465f1b0bc80a0000000000000000000000000000000000000000000000000000000000000000988000000000000000002a056e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b4218080a00000000000000000000000000000000000000000000000000000000000000000f861b85f02f85c01800103830186a080808d602a60025560015f5360015ff3c001a06c0cc511fcc3fa0873ef4a7a65c9bc223745df8c6d455a78470ec67dc5056452a0775759589449efe90ba49854a93c0dd0146a8fe002010d96e7f647f877b2a95dc0c0","expectedParentHash":"d40c7d8470efea18ce5d4fbd8c76b68558ea49416059823a3d5f926e2a7190a0","blockHash":"09504385ac4662050406c45cfb2309987982846c583032cd337e18043de8d498","transactionFuels":["1000"]};
function makeCases(f3,f7) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const req={...clone(f7),accounts:clone(f3.accounts)};
  const check=(v,m)=>{if(!v)throw Error(m)};
  check(req.schemaVersion===7 && f3.schemaVersion===3,"schema");
  check(req.expectedParentHash===f3.expectedParentHash && req.blockHash===f3.blockHash,"hash cross-check");
  check(req.blockRlp.length===1368 && req.accounts.length===4 && req.transactionFuels.length===1,"fixture inventory");
  const positive={status:"beacon-prelude-withdrawals-bound-checked",stateRoot:f3.childHeader[3],transactionRoot:f3.childHeader[4],receiptsRoot:f3.childHeader[5],logsBloom:f3.childHeader[6],withdrawalsRoot:f3.childHeader[16],receipts:1};
  const cases=[{id:"positive",request:req,expected:positive}];
  const rows=[
    [125,"54","55","d73d9be1fc933e9d7a6d16c86219cc874ba2ff51cc71ebaf72f92b7ea22a7425","stateRootMismatch"],
    [158,"e0","e1","5319d04559fe3e95c4b82dd99e0f65db9a339d678890d71e71fc881d5c081a5e","transactionRootMismatch"],
    [191,"08","09","c814770ea8bffb7d18c63482c0852dfad64083d30a6560b18813d70e9cf80427","receiptRootMismatch"],
    [450,"00","01","964e36ad235353d82cbbe3c74f84a2c2f28e46ffb05027f243e3e96ff4d07116","logsBloomMismatch"],
    [547,"21","20","8c90f8de1b19ac235a00e5a418cbecb2c3dd6815daafb4af3d5e147a1502c258","withdrawalRootMismatch"]
  ];
  for(const [offset,old,next,hash,reason] of rows){
    const p=2*offset;
    check(req.blockRlp.slice(p,p+2)===old,"unexpected source byte "+offset);
    const mutated=req.blockRlp.slice(0,p)+next+req.blockRlp.slice(p+2);
    const withdrawal=reason==="withdrawalRootMismatch";
    const expected={status:withdrawal?"withdrawal-refused":"commitment-refused",reason};
    cases.push({id:reason,request:{...clone(req),blockRlp:mutated,blockHash:hash},expected});
    cases.push({id:reason+"-stale-digest",request:{...clone(req),blockRlp:mutated},expected:withdrawal?expected:{status:"block-hash-refused",reason:"hashMismatch"}});
  }
  for(const fuels of [[],["1000","1000"]]){
    cases.push({id:"fuel-count-"+fuels.length,request:{...clone(req),transactionFuels:fuels},expected:{status:"indeterminate",reason:"transaction-list-fuel-count"}});
  }
  appendWitnessCases(cases,req);
  appendWireCases(cases,req);
  appendEnvelopeCases(cases,req,f3);
  return cases;
}
function checkResponse(c,actual){
  const e=c.expected;
  if(!actual || typeof actual!=="object" || Array.isArray(actual)) throw Error(c.id+": non-object");
  if(Object.keys(actual).sort().join(",")!==Object.keys(e).sort().join(","))throw Error(c.id+": wrong response fields");
  for(const k of Object.keys(e)){
    const allowQualified=k==="reason" && ["transactionRootMismatch","receiptRootMismatch","logsBloomMismatch"].includes(e[k]);
    if(actual[k]!==e[k] && !(allowQualified && actual[k]==="EVMCleanroom.OrderedCommitments.Error."+e[k]))throw Error(c.id+": wrong "+k+" "+JSON.stringify(actual[k]));
  }
}
function selftest(cases){
  let positives=0,negative=0;
  for(const c of cases){
    checkResponse(c,c.expected);positives++;
    for(const k of Object.keys(c.expected)){
      const wrong={...c.expected,[k]:c.expected[k]===null?0:null};
      let rejected=false;try{checkResponse(c,wrong)}catch{rejected=true}
      if(!rejected)throw Error("accepted wrong field "+c.id+" "+k);
      negative++;
    }
    const extra={...c.expected,unexpected:"00"};
    let rejected=false;try{checkResponse(c,extra)}catch{rejected=true}
    if(!rejected)throw Error("accepted extra field");negative++;
  }
  for(const c of cases.filter(c=>["transactionRootMismatch","receiptRootMismatch","logsBloomMismatch"].includes(c.id))){
    checkResponse(c,{...c.expected,reason:"EVMCleanroom.OrderedCommitments.Error."+c.expected.reason});positives++;
    for(const bad of ["not-"+c.expected.reason,c.expected.reason+"-extra","Other.Error."+c.expected.reason]){
      let rejected=false;try{checkResponse(c,{...c.expected,reason:bad})}catch{rejected=true}
      if(!rejected)throw Error("accepted unrelated label");negative++;
    }
  }
  for(const c of cases.slice(1)){
    let rejected=false;try{checkResponse(c,cases[0].expected)}catch{rejected=true}
    if(!rejected)throw Error("accepted success on negative");negative++;
  }
  let rejected=false;try{checkResponse(cases[0],cases[1].expected)}catch{rejected=true}
  if(!rejected)throw Error("accepted blanket refusal");negative++;
  return {cases:cases.length,acceptedMockResponses:positives,rejectedMockResponses:negative};
}
function appendWitnessCases(cases, req) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const assert=(v,m)=>{if(!v)throw Error(m)};
  const [sender,beneficiary,target,beacon]=req.accounts;
  assert(req.accounts.length===4 && sender.accountProof.length===2 && beneficiary.accountProof.length===2 && target.accountProof.length===1 && beacon.accountProof.length===1,"fixture account inventory");
  assert(BigInt(beacon.address)===BigInt("0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02"),"beacon address");
  assert(BigInt(target.address)===BigInt("0x9ce839ca36561d33bbc25a7e720c7d12e6ad1e45"),"creation address");
  const ind=reason=>({status:"indeterminate",index:null,reason});
  const witness=reason=>ind("state-witness: "+reason);
  const missing=witness("trie-proof: missing-referenced-node");
  const add=(id,edit,expected)=>{
    const request=clone(req);edit(request);
    assert(request.blockRlp===req.blockRlp && request.parentHeaderRlp===req.parentHeaderRlp && request.blockHash===req.blockHash,"wire changed");
    cases.push({id,request,expected});
  };
  add("sender-proof-root-omitted",q=>{q.accounts[0].accountProof.shift()},missing);
  add("sender-proof-leaf-omitted",q=>{q.accounts[0].accountProof.pop()},missing);
  add("sender-proof-root-mutated",q=>{const p=q.accounts[0].accountProof[0];q.accounts[0].accountProof[0]=p.slice(0,-2)+(p.endsWith("00")?"01":"00")},missing);
  add("sender-code-not-committed",q=>{q.accounts[0].codeHex="01"},witness("code-hash-mismatch"));
  add("absent-target-with-code",q=>{q.accounts[2].codeHex="01"},witness("absent-account-has-code"));
  add("duplicate-account",q=>{q.accounts.push(clone(q.accounts[0]))},witness("duplicate-account"));
  add("missing-beacon-witness",q=>{q.accounts.pop()},ind("beacon-roots-account-unavailable"));
  add("duplicate-before-proof",q=>{q.accounts[0].accountProof=[];q.accounts.push(clone(q.accounts[0]))},witness("duplicate-account"));
  add("anchor-before-proof",q=>{q.accounts[0].accountProof=[];q.expectedParentHash="00".repeat(32)}, {status:"parent-anchor-refused",reason:"parentHashMismatch"});
}

function appendWireCases(cases,req) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const assert=(v,m)=>{if(!v)throw Error(m)};
  const hex=n=>n.toString(16).padStart(n.toString(16).length+(n.toString(16).length%2),"0");
  const rlp=(payload,list)=>{
    const len=payload.length/2;
    assert(Number.isInteger(len),"hex width");
    if(!list&&len===1&&parseInt(payload,16)<128)return payload;
    if(len<56)return hex((list?192:128)+len)+payload;
    const l=hex(len);
    return hex((list?247:183)+l.length/2)+l+payload;
  };
  const list=(...items)=>rlp(items.join(""),true);
  const bytes=x=>rlp(x,false);
  const raw=req.blockRlp;
  assert(raw.length===1368 && raw.startsWith("f902a9"),"outer fixture");
  const h=raw.slice(6,6+580*2), tx=raw.slice(6+580*2,6+(580+99)*2);
  const suffix=raw.slice(6+(580+99)*2);
  assert(h.startsWith("f90241") && tx.startsWith("f861b85f02") && suffix==="c0c0","wire inventory");
  assert(list(h,tx,"c0","c0")===raw,"wire reconstruction");
  const block=(t)=>list(h,t,"c0","c0");
  const add=(id,edit,status,reason)=>{
    const q=clone(req);edit(q);
    assert(q.blockHash===req.blockHash&&q.expectedParentHash===req.expectedParentHash,"anchor changed");
    assert(q.blockRlp!==raw || JSON.stringify(q.transactionFuels)!==JSON.stringify(req.transactionFuels),"no mutation");
    cases.push({id,request:q,expected:{status,reason}});
  };
  const wire=(id,encoded,reason,status="block-wire-refused")=>add(id,q=>{q.blockRlp=encoded},status,"block-wire-"+reason);
  const tw=(id,member,reason,status="transaction-wire-refused")=>add(id,q=>{q.blockRlp=block(list(member))},status,"transaction-list-"+reason);
  wire("wire-trailing",raw+"00","rlp:trailing bytes");
  wire("wire-truncated",raw.slice(0,-2),"rlp:truncated item");
  wire("wire-nonminimal-length","fa00"+raw.slice(2),"rlp:nonminimal length");
  wire("wire-not-list",bytes(raw.slice(6)),"rlp:expected list");
  wire("wire-three-members",list(h,tx,"c0"),"rlp:arity");
  wire("wire-six-members",list(h,tx,"c0","c0","c0","c0"),"rlp:arity");
  wire("wire-nonempty-ommers",list(h,tx,"c1c0","c0"),"rlp:nonempty ommers");
  wire("wire-header-as-bytes",list(bytes(h),tx,"c0","c0"),"rlp:expected list members");
  wire("wire-inner-noncanonical",list("c28101",tx,"c0","c0"),"rlp:nonminimal single byte");
  let deep="c0";for(let i=0;i<64;i++)deep=list(deep);
  wire("wire-depth-resource",list(deep,tx,"c0","c0"),"resource-limit","indeterminate");
  tw("wire-empty-transaction","80","rlp:expected legacy list or typed bytes");
  tw("wire-transaction-tag-4","04","type-unavailable","indeterminate");
  tw("wire-transaction-tag-high",bytes("80"),"rlp:expected legacy list or typed bytes");
  add("wire-fuel-budget",q=>{q.transactionFuels=["1000001"]},"indeterminate","transaction-list-resource-limit");
  add("wire-fuel-inventory",q=>{q.transactionFuels=Array(257).fill("0")},"indeterminate","transaction-list-resource-limit");
}

function appendEnvelopeCases(cases,req,f3) {
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const clone=x=>JSON.parse(JSON.stringify(x));
  const hex=n=>{const s=n.toString(16);return s.length%2?"0"+s:s};
  const rlp=(p,l)=>{
    const n=p.length/2;
    assert(Number.isInteger(n)&&/^[0-9a-f]*$/.test(p),"invalid hex");
    if(!l&&n===1&&parseInt(p,16)<128)return p;
    if(n<56)return hex((l?192:128)+n)+p;
    const b=hex(n);return hex((l?247:183)+b.length/2)+b+p;
  };
  const list=xs=>rlp(xs.join(""),true), bytes=x=>rlp(x,false);
  const scalar=x=>bytes(x===0n?"":hex(x));
  // Decode only the known fixture's top-level items; never use this for a validity verdict.
  const split=(p)=>{
    const b=Uint8Array.from(p.match(/../g)||[],x=>parseInt(x,16));
    const out=[];
    let i=0;
    while(i<b.length){
      const start=i,tag=b[i++];
      let n=0;
      if(tag<128){out.push(p.slice(start*2,i*2));continue;}
      if(tag<=183)n=tag-128;
      else if(tag>=192&&tag<=247)n=tag-192;
      else {
        const k=tag-(tag<192?183:247);
        assert(k>0&&k<=4&&i+k<=b.length&&b[i]!==0,"length prefix");
        for(let j=0;j<k;j++)n=n*256+b[i++];
        assert(n>=56,"nonminimal length");
      }
      assert(i+n<=b.length,"extent");
      i+=n;out.push(p.slice(start*2,i*2));
    }
    return out;
  };
  const raw=f3.transactions[0].rawHex;
  assert(raw.startsWith("02f85c")&&raw.length===190,"fixture typed transaction");
  const fs=split(raw.slice(6));
  assert(fs.length===12&&fs[1]==="80"&&fs[5]==="80"&&fs[8]==="c0"&&fs[9]==="01","fixture fields");
  assert("02"+list(fs)===raw,"envelope exact reconstruction");
  const full=split(req.blockRlp.slice(6));
  assert(full.length===4&&full[2]==="c0"&&full[3]==="c0"&&full[1]===list([bytes(raw)]),"block exact members");
  assert(list(full)===req.blockRlp,"block exact reconstruction");
  const change=(i,v)=>{const xs=fs.slice();assert(xs[i]!==v,"no field mutation");xs[i]=v;return "02"+list(xs)};
  const n=BigInt("0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141");
  const signature="invalid-signature", malformed=s=>"signed-envelope: "+s;
  const badR=change(10,"80"),badParity=change(9,"02"),badDest=change(5,"01");
  const add=(id,txs,reason,index=0,status="rejected")=>{
    const q=clone(req);
    q.blockRlp=list([full[0],list(txs.map(tx=>parseInt(tx.slice(0,2),16)>=192?tx:bytes(tx))),full[2],full[3]]);
    q.transactionFuels=txs.map(()=>req.transactionFuels[0]);
    assert(q.blockRlp!==req.blockRlp&&q.blockHash===req.blockHash&&q.expectedParentHash===req.expectedParentHash,"header anchor");
    const tag=parseInt(q.blockRlp.slice(0,2),16);
    assert(tag>=192,"block list prefix");
    const prefixBytes=tag<=247?1:1+tag-247;
    const actualMembers=split(q.blockRlp.slice(2*prefixBytes));
    assert(actualMembers[0]===full[0]&&actualMembers[2]===full[2]&&actualMembers[3]===full[3],"non-transaction bytes changed");
    cases.push({id,request:q,expected:{status,index,reason}});
  };
  add("envelope-parity-2",[badParity],signature);
  add("envelope-r-zero",[badR],signature);
  add("envelope-r-order",[change(10,scalar(n))],signature);
  add("envelope-s-zero",[change(11,"80")],signature);
  add("envelope-s-high",[change(11,scalar(n/2n+1n))],signature);
  add("envelope-nonce-leading-zero",[change(1,"00")],malformed("nonminimal integer"));
  add("envelope-r-leading-zero",[change(10,bytes("00"+"01".repeat(31)))],malformed("nonminimal integer"));
  add("envelope-r-33-byte",[change(10,bytes("01".repeat(33)))],malformed("integer width"));
  add("envelope-destination-width",[badDest],malformed("destination width"));
  add("envelope-destination-list",[change(5,"c0")],malformed("expected byte string"));
  add("envelope-access-list-bytes",[change(8,"80")],malformed("expected list"));
  add("envelope-access-tuple-width",[change(8,list(["c0"]))],malformed("access tuple width"));
  add("envelope-field-count",["02"+list(fs.slice(0,11))],malformed("signed-field-count"));
  add("envelope-inner-truncated",[raw.slice(0,-2)],malformed("truncated item"));
  add("envelope-inner-trailing",[raw+"00"],malformed("trailing bytes"));
  add("envelope-blob-creation",["03"+list([...fs.slice(0,9),"01","c0",...fs.slice(9)])],malformed("blob-creation"));
  add("envelope-legacy-v-invalid",[list([fs[1],fs[3],fs[4],fs[5],fs[6],fs[7],"01",fs[10],fs[11]])],signature);
  add("envelope-first-signature",[badR,badDest],signature);
  add("envelope-first-destination",[badDest,badR],malformed("destination width"));
  add("envelope-valid-creation-then-signature",[raw,badR],signature,1);
  // EIP-2930 grammar within the actual signed type-2 envelope. All
  // malformed cases retain the original header and parent commitment.
  const addr=bytes("00".repeat(20)), slot=bytes("00".repeat(32));
  const tuple=(...items)=>list([list(items)]);
  const access=(encoded)=>change(8,encoded);
  const shortKey=access(tuple(addr,list([bytes("00".repeat(31))])));
  const wrongAccess=[
    ["entry-bytes",list(["80"]),"expected list"],
    ["tuple-empty",tuple(),"access tuple width"],
    ["tuple-one",tuple(addr),"access tuple width"],
    ["tuple-three",tuple(addr,"c0","80"),"access tuple width"],
    ["address-short",tuple(bytes("00".repeat(19)),"c0"),"fixed byte width"],
    ["address-long",tuple(bytes("00".repeat(21)),"c0"),"fixed byte width"],
    ["address-list",tuple("c0","c0"),"expected byte string"],
    ["keys-bytes",tuple(addr,"80"),"expected list"],
    ["key-short",tuple(addr,list([bytes("00".repeat(31))])),"fixed byte width"],
    ["key-long",tuple(addr,list([bytes("00".repeat(33))])),"fixed byte width"],
    ["key-list",tuple(addr,list(["c0"])),"expected byte string"]
  ];
  for(const [id,encoded,reason] of wrongAccess)
    add("access-"+id,[access(encoded)],malformed(reason));
  // A fourth tuple field exceeds the local members cap before arity
  // checking. Do not misreport a resource refusal as protocol rejection.
  const capped=access(tuple(addr,"c0","80","80"));
  add("access-tuple-cap",[capped],"resourceLimit",0,"indeterminate");
  add("access-after-creation",[raw,shortKey],malformed("fixed byte width"),1);
  add("access-cap-after-creation",[raw,capped],"resourceLimit",1,"indeterminate");
  const both=(edits)=>{const xs=fs.slice();for(const [i,v] of edits)xs[i]=v;return "02"+list(xs)};
  const badKeyList=tuple(addr,list(["c0"]));
  add("access-parity-first",[both([[8,badKeyList],[9,"02"]])],signature);
  add("access-destination-first",[both([[5,"01"],[8,badKeyList]])],malformed("destination width"));
  add("access-before-recovery",[both([[8,badKeyList],[10,"80"]])],malformed("expected byte string"));
  // Correct widths and list structure do reach signature recovery.
  add("access-canonical-reaches-recovery",[both([[8,tuple(addr,list([slot]))],[10,"80"]])],signature);
  add("access-empty-keys-reaches-recovery",[both([[8,tuple(addr,"c0")],[10,"80"]])],signature);
  // EIP-4844 envelope grammar; deliberately zero r prevents any claim
  // about valid signatures, versioned-hash semantics or blob sidecars.
  const versioned=bytes("01"+"00".repeat(31));
  const blob=(edits=[])=>{
    const xs=[...fs.slice(0,9),"01",list([versioned]),...fs.slice(9)];
    xs[5]=addr;xs[12]="80";
    for(const [i,v] of edits)xs[i]=v;
    return "03"+list(xs);
  };
  const blobShort=blob([[10,list([bytes("01"+"00".repeat(30))])]]);
  const blobCap=blob([[10,list(Array(129).fill(versioned))]]);
  const blobRows=[
    ["cap-list",blob([[9,"c0"]]),malformed("expected integer bytes")],
    ["cap-leading-zero",blob([[9,"00"]]),malformed("nonminimal integer")],
    ["cap-width",blob([[9,bytes("01".repeat(33))]]),malformed("integer width")],
    ["hashes-bytes",blob([[10,"80"]]),malformed("expected list")],
    ["hash-short",blobShort,malformed("fixed byte width")],
    ["hash-long",blob([[10,list([bytes("01"+"00".repeat(32))])]]),malformed("fixed byte width")],
    ["hash-list",blob([[10,list(["c0"])]]),malformed("expected byte string")],
    ["canonical-shape",blob(),signature],
    ["empty-list-shape",blob([[10,"c0"]]),signature],
    ["128-hash-shape",blob([[10,list(Array(128).fill(versioned))]]),signature],
    ["destination-before-blob",blob([[5,"80"],[10,"80"]]),malformed("blob-creation")],
    ["access-before-blob",blob([[8,"80"],[10,"80"]]),malformed("expected list")],
    ["parity-before-blob",blob([[11,"02"],[10,"80"]]),signature],
    ["fee-before-hashes",blob([[9,"00"],[10,"80"]]),malformed("nonminimal integer")]
  ];
  for(const [id,tx,reason] of blobRows)add("blob-"+id,[tx],reason);
  add("blob-hash-cap",[blobCap],"resourceLimit",0,"indeterminate");
  add("blob-after-creation",[raw,blobShort],malformed("fixed byte width"),1);
  add("blob-cap-after-creation",[raw,blobCap],"resourceLimit",1,"indeterminate");
  // Canonical RLP inside opaque EIP-2718 bytes, not the outer block list.
  const nested=(depth)=>{let item="80";for(let i=0;i<depth;i++)item=list([item]);return item;};
  const nonminimal=change(1,"8101");
  const rootPayload=fs.join("");
  const rlpRows=[
    ["root-nonminimal-length","02f9005c"+rootPayload,"nonminimal length"],
    ["root-nonminimal-long-form","02f80180","nonminimal long form"],
    ["root-truncated-length","02f901","truncated length"],
    ["root-not-list","0280","expected list"],
    ["nested-single-byte",nonminimal,"nonminimal single byte"],
    ["nested-long-form",change(7,"b80180"),"nonminimal long form"],
    ["nested-length-zero",change(7,"b9000180"),"nonminimal length"],
    ["nested-access-single-byte",change(8,list([list([addr,list(["8101"])])])),"nonminimal single byte"],
    ["field-count-15","02"+list([...fs,"80","80","80"]),"signed-field-count"],
    ["depth-64",change(7,nested(63)),"expected byte string"],
    ["canonical-before-parity",both([[7,"8101"],[9,"02"]]),"nonminimal single byte"]
  ];
  for(const [id,tx,reason] of rlpRows)add("rlp-"+id,[tx],malformed(reason));
  const depthCap=change(7,nested(64));
  add("rlp-field-count-cap",["02"+list([...fs,"80","80","80","80"])],"resourceLimit",0,"indeterminate");
  add("rlp-depth-cap",[depthCap],"resourceLimit",0,"indeterminate");
  add("rlp-depth-cap-after-creation",[raw,depthCap],"resourceLimit",1,"indeterminate");
  add("rlp-nonminimal-after-creation",[raw,nonminimal],malformed("nonminimal single byte"),1);
  // Distinguish the 4096-byte trie/scalar cap from signed transaction size.
  // Zero r isolates decoding: no claim of valid execution or gas sufficiency.
  const largeData=size=>both([[7,bytes("a5".repeat(size))],[10,"80"]]);
  const offset=largeData(4000).length/2-4000;
  for(const size of [4095,4096,4097]){
    const tx=largeData(size-offset);
    assert(tx.length/2===size,"exact envelope size");
    add("size-envelope-"+size,[tx],signature);
  }
  for(const size of [4096,4097,65536])
    add("size-data-"+size,[largeData(size)],signature);
  const scalarCap=both([[1,bytes("01".repeat(4097))],[10,"80"]]);
  add("size-scalar-4096",[both([[1,bytes("01".repeat(4096))],[10,"80"]])],malformed("integer width"));
  add("size-scalar-4097",[scalarCap],"resourceLimit",0,"indeterminate");
  add("size-scalar-cap-after-creation",[raw,scalarCap],"resourceLimit",1,"indeterminate");
  const accessCount=n=>both([[8,list(Array(n).fill(list([addr,"c0"])))],[10,"80"]]);
  const keyCount=n=>both([[8,tuple(addr,list(Array(n).fill(slot)))],[10,"80"]]);
  add("size-access-4096",[accessCount(4096)],signature);
  add("size-access-4097",[accessCount(4097)],"resourceLimit",0,"indeterminate");
  add("size-keys-4096",[keyCount(4096)],signature);
  add("size-keys-4097",[keyCount(4097)],"resourceLimit",0,"indeterminate");
  add("size-keys-cap-after-creation",[raw,keyCount(4097)],"resourceLimit",1,"indeterminate");
  // Aggregate occurrences, not distinct keys or individual tuple counts.
  // Repeated zero keys are canonical; zero r isolates the admission boundary.
  const aggregate=(counts,tail=[],parity="01")=>both([
    [8,list([...counts.map(n=>list([addr,list(Array(n).fill(slot))])),...tail])],
    [9,parity],[10,"80"]]);
  const four=[4096,4096,4096,4096];
  const excess=aggregate([...four,1]);
  add("aggregate-16383",[aggregate([4096,4096,4096,4095])],signature);
  add("aggregate-16384",[aggregate(four)],signature);
  add("aggregate-16385",[excess],"resourceLimit",0,"indeterminate");
  add("aggregate-16384-many-entries",[aggregate(Array(4096).fill(4))],signature);
  add("aggregate-after-creation",[raw,excess],"resourceLimit",1,"indeterminate");
  add("aggregate-parity-first",[aggregate([...four,1],[],"02")],signature);
  // The existing decoder validates every individual entry before summing.
  const badLate=list([addr,list([bytes("00".repeat(31))])]);
  add("aggregate-late-malformed",[aggregate([...four,1],[badLate])],malformed("fixed byte width"));


}

function checkedProcess(c,p) {
  if(p.error || p.signal || p.status !== 0) throw Error(c.id+": process failure: "+String(p.error||p.signal||p.status));
  if(typeof p.stdout!=="string") throw Error(c.id+": missing stdout");
  let actual;
  try { actual=JSON.parse(p.stdout); } catch { throw Error(c.id+": invalid JSON"); }
  checkResponse(c,actual);
}
function runCases(cases,invoke,record) {
  let checked=0;
  for(const c of cases) {
    checkedProcess(c,invoke(c));
    checked++;
    record({id:c.id,checked});
  }
  return {checked,expected:cases.length};
}
function runnerSelftest(cases) {
  const good=c=>({status:0,signal:null,stdout:JSON.stringify(c.expected)});
  let records=[];
  const ok=runCases(cases,good,x=>records.push(x));
  if(ok.checked!==cases.length||records.length!==cases.length||records.some((x,i)=>x.id!==cases[i].id||x.checked!==i+1))throw Error("runner lost or reordered records");
  const controls=[
    c=>({...good(c),status:1}),
    c=>({...good(c),signal:"SIGKILL",status:null}),
    c=>({...good(c),error:new Error("ETIMEDOUT")}),
    c=>({...good(c),error:new Error("ENOENT")}),
    c=>({...good(c),stdout:""}),
    c=>({...good(c),stdout:"{}"}),
    c=>({...good(c),stdout:JSON.stringify({...c.expected,unexpected:1})}),
    c=>({...good(c),stdout:JSON.stringify({...c.expected,status:"unexpected-success"})}),
    c=>({...good(c),stdout:good(c).stdout+"\nextra"}),
    c=>({...good(c),stdout:null})
  ];
  for(const mutation of controls) {
    records=[];let invoked=0,refused=false;
    try { runCases(cases,c=>{invoked++;return invoked===2?mutation(c):good(c);},x=>records.push(x)); }
    catch(e) { refused=String(e).includes(cases[1].id); }
    if(!refused||invoked!==2||records.length!==1||records[0].id!==cases[0].id)throw Error("runner failed to stop or report exact failing case");
  }
  return {acceptedMockProcesses:ok.checked,rejectedMockProcesses:controls.length,allControlsStoppedAtSecondCase:true};
}

const args=process.argv.slice(2);

// Independent full-block commitment oracle for two orders of the same
// synthetic signed envelopes. Only parent proofs enter the native runner.
async function appendOrderedCreationCases(cases,seed,withLog=false,reverts=false,withStorage=false,clearStorage=false,kinds=[2,2],accessCopies=0) {
  const {default:assert}=await import('node:assert/strict');
  const {RLP,bytes,hex,nat,fixed,keccak,bytesToBigInt,ecrecover,publicToAddress,
    buildStateWitness,checkStateWitness,MerklePatriciaTrie,checkSources}=await import('./oracle.mjs');
  checkSources();
  assert(!reverts||withLog||withStorage);
  assert(!(withLog&&withStorage));
  assert(!clearStorage||withStorage);
  const mixed=kinds.join(',')!=='2,2';
  assert([0,1,2].includes(accessCopies));
  assert(!mixed||(accessCopies?(!withLog&&(!reverts||clearStorage)&&withStorage&&(!clearStorage||accessCopies===1)&&kinds.join(',')==='2,1'):
    (!withLog&&!reverts&&!withStorage&&!clearStorage&&
      (kinds.join(',')==='0,1'||kinds.join(',')==='1,0'))));
  assert(!accessCopies||mixed);
  const runtime=clearStorage?(reverts?'5f6002555f5ffd':'5f6002555f5ff3'):withStorage?(reverts?'602b6002555f5ffd':'602b6002555f5ff3'):withLog?(reverts?'602a5f52600160205fa160205ffd':'602a5f52600160205fa160205ff3'):'602a5f5260205ff3';
  const initcode=(withStorage?'602a600255':'')+(clearStorage?'66'+runtime+'5f5260076019f3':withLog?'6d'+runtime+'5f52600e6012f3':'67'+runtime+'5f5260086018f3');
  assert.equal(bytes(runtime).length,clearStorage?7:withLog?14:8);
  assert.equal(bytes(initcode).length,clearStorage?20:withStorage?21:withLog?22:16);
  assert(bytes(initcode).every(x=>x!==0));
  // Independent gas equations: one initcode word, one memory word,
  // unchanged init execution (17 gas), and 200 gas per deployed byte.
  const createGas=53000n+16n*BigInt(bytes(initcode).length)+2n+17n+200n*BigInt(bytes(runtime).length)+(withStorage?22106n:0n);
  // Cold nonzero-to-different-nonzero SSTORE: 2100 + 2900; two PUSH1 and two PUSH0.
  // EIP-3529: successful clean nonzero-to-zero SSTORE earns 4800 refund,
  // capped at one fifth of pre-refund transaction gas. REVERT discards it.
  const clearGrossGas=21000n+2100n+2900n+2n+3n+2n+2n;
  const clearRefund=4800n<clearGrossGas/5n?4800n:clearGrossGas/5n;
  const executedCallGas=clearStorage?clearGrossGas-(reverts?0n:clearRefund):withStorage?21000n+2100n+2900n+3n+3n+2n+2n:21016n+(withLog?3n+3n+2n+375n+375n+8n*32n:0n);
  assert.equal(createGas,clearStorage?76845n:withStorage?77061n:withLog?56171n:54875n);
  assert.equal(executedCallGas,clearStorage?(reverts?26009n:21209n):withStorage?26010n:withLog?22030n:21016n);
  function envelope(to,value,data,kind) {
    const fields=RLP.decode(bytes(seed.transactions[0].rawHex).slice(1));
    fields[1]=nat(0); fields[2]=nat(1); fields[3]=nat(3); fields[4]=nat(100000);
    fields[5]=to===null?bytes(''):fixed(to,20);
    fields[6]=nat(value); fields[7]=bytes(data); fields[8]=[];
    if(accessCopies&&kind===1) {
      assert(to!==null);
      fields[8]=Array.from({length:accessCopies},()=>[fixed(to,20),[fixed(2n,32)]]);
    }
    const parity=bytesToBigInt(fields[9]), r=fields[10], s=fields[11];
    let signing,raw,member;
    if(kind===0) {
      // EIP-155 chain 1: legacy list body, v = 35 + 2*chain + parity.
      const body=[fields[1],fields[3],fields[4],fields[5],fields[6],fields[7]];
      signing=RLP.encode([...body,nat(1),nat(0),nat(0)]);
      member=[...body,nat(37n+parity),r,s];
      raw=RLP.encode(member);
    } else if(kind===1) {
      // EIP-2930: prefix 01, no dynamic priority fee field.
      const body=[fields[0],fields[1],fields[3],fields[4],fields[5],fields[6],fields[7],fields[8]];
      signing=Uint8Array.from([1,...RLP.encode(body)]);
      raw=Uint8Array.from([1,...RLP.encode([...body,fields[9],r,s])]);
      member=raw;
    } else {
      assert.equal(kind,2);
      signing=Uint8Array.from([2,...RLP.encode(fields.slice(0,9))]);
      raw=Uint8Array.from([2,...RLP.encode(fields)]);
      member=raw;
    }
    // Recover from fixed synthetic r/s; no signing key or network.
    const sender=bytesToBigInt(publicToAddress(ecrecover(keccak(signing),parity+27n,
      fixed(bytesToBigInt(r),32),fixed(bytesToBigInt(s),32))));
    assert.equal(hex(RLP.encode(member))===hex(raw),kind===0);
    return {sender,raw,member,kind};
  }
  const creation=envelope(null,7,initcode,kinds[0]);
  const target=bytesToBigInt(keccak(RLP.encode([fixed(creation.sender,20),nat(0)])).slice(12));
  const call=envelope(target,0,'',kinds[1]);
  // Separately generated known answers for the four recovery domains.
  // Python RLP, libnettle Keccak permutation and OpenSSL ECDSA verification.
  if(accessCopies&&clearStorage) {
    const pin=reverts?
      ['bd64f8b59bf947920c9e4a79c99326f4167f1760','c3fbab4a4d6ccb863d145dee9d6dd12f304b2210','5909b1a415d01b9d3dc602389506ada7406b09a4',102,158]:
      ['6e37a10e88786cd84981dde47df4484defdb07fc','64fc76b347e0f65ead0ca0d658b8e0399ab847f2','7e7fc2482506c19ee5fb363d516328febf891993',102,158];
    assert.deepEqual([hex(fixed(creation.sender,20)),hex(fixed(target,20)),hex(fixed(call.sender,20)),
      creation.raw.length,call.raw.length],pin);
  } else if(accessCopies) {
    // Independent Python RLP, libnettle Keccak and OpenSSL ECDSA verification.
    const pins={1:['0f012316aa2b9eb1161b0fd65311d632e3909083',158],
      2:['a16e3a63f446aadbf7cd2a802667f3fcea161dd4',214]};
    assert.deepEqual([hex(fixed(creation.sender,20)),hex(fixed(target,20)),creation.raw.length],
      ['e1f5e496855f52a598c83e54ba8e2b7d7c0c1fd4','d8a4c55248b66e2aab8d7e967c2997b86f1fea12',103]);
    assert.deepEqual([hex(fixed(call.sender,20)),call.raw.length],pins[accessCopies]);
  } else if(mixed) {
    const pins={
      '0,1':['68890c86853bb4162b8c5f090018400e8a27bde3','95f23bc020834d7192c37973e7b10fcf487643d3','ddc0ceee7f194a808183def91b0bbc000f4b01cd',94,101],
      '1,0':['3077592b7569af194d51121fa9657d98594b3ae1','3eb86c9e468b3da895ad1c3dfaa8996cdf21c737','9f71b2a10d48e890a8086a980690cd97b06210f3',97,98]
    };
    assert.deepEqual([hex(fixed(creation.sender,20)),hex(fixed(call.sender,20)),
      hex(fixed(target,20)),creation.raw.length,call.raw.length],pins[kinds.join(',')]);
  }
  const beacon=BigInt('0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02');
  assert.equal(new Set([creation.sender,call.sender,target,196n,beacon]).size,5);
  const record=(address,exists,balance,nonce,codeHex='',storage=[])=>({address:String(address),exists,
    balance:String(balance),nonce:String(nonce),codeHex,storage});
  const balance=1000000000000000n;
  const initial=[record(creation.sender,true,balance,0),record(call.sender,true,balance,0),
    record(196n,true,11,1),record(target,false,0,0),record(beacon,false,0,0)];
  const witness=await buildStateWitness(initial);
  await checkStateWitness(witness,initial);
  const parent=seed.parentHeader.map(bytes);
  parent[3]=bytes(witness.stateRoot);
  const parentRlp=RLP.encode(parent), parentHash=hex(keccak(parentRlp));
  async function orderedRoot(values) {
    const trie=new MerklePatriciaTrie({useKeyHashing:false});
    for(const [i,v] of values.entries()) await trie.put(RLP.encode(nat(i)),v);
    return hex(trie.root());
  }
  const roots=[];
  for(const reverse of [false,true]) {
    const id=(reverse?'wire-call-before-creation':'wire-creation-before-call')+(clearStorage?(reverts?'-storage-clear-revert':'-storage-clear'):withStorage?(reverts?'-storage-revert':'-storage'):reverts?'-log1-revert':withLog?'-log1':'')+(mixed?'-kinds-'+kinds.join('-'):'')+(accessCopies?'-access-'+accessCopies:'');
    const ordered=reverse?[call,creation]:[creation,call];
    // EIP-2930 charges every list occurrence; EIP-2929 warms the same slot once.
    const accessCost=4300n*BigInt(accessCopies);
    const callGas=(reverse?21000n:executedCallGas-(accessCopies?2100n:0n))+accessCost, total=createGas+callGas;
    if(accessCopies&&clearStorage) {
      const warmGross=clearGrossGas-2100n+accessCost;
      assert(warmGross/5n>=4800n);
      assert.equal(total,reverse?102145n:reverts?105054n:100254n);
    } else if(accessCopies) assert.equal(total,reverse?(accessCopies===1?102361n:106661n):(accessCopies===1?105271n:109571n));
    const final=[record(creation.sender,true,balance-3n*createGas-7n,1),
      record(call.sender,true,balance-3n*callGas,1),record(196n,true,11n+total,1),
      record(target,true,7,1,runtime,withStorage&&!(clearStorage&&!reverse&&!reverts)?[{key:'2',value:reverse||reverts?'42':'43'}]:[]),record(beacon,false,0,0)];
    const post=await buildStateWitness(final);
    await checkStateWitness(post,final);
    const transactionRoot=await orderedRoot(ordered.map(x=>x.raw));
    // Ethereum receipt log: [emitting address, topics, data]; only
    // the call after creation can execute this LOG1.
    const logAddress=fixed(target,20), topic=fixed(1,32), data=fixed(42,32);
    const emitted=withLog&&!reverse?[[logAddress,[topic],data]]:[];
    const reverted=reverts&&!reverse;
    const emittedBloom=new Uint8Array(256);
    for(const [address,topics] of emitted) for(const item of [address,...topics]) {
      const h=keccak(item);
      for(let i=0;i<6;i+=2) {
        const bit=((h[i]<<8)|h[i+1])&2047;
        emittedBloom[255-(bit>>3)]|=1<<(bit&7);
      }
    }
    const logs=reverted?[]:emitted;
    const bloom=reverted?new Uint8Array(256):emittedBloom;
    assert.equal(bloom.some(x=>x!==0),withLog&&!reverse&&!reverts);
    const receipt=(gas,receiptBloom=new Uint8Array(256),receiptLogs=[],status=1,kind=2)=>{
      const body=RLP.encode([nat(status),nat(gas),receiptBloom,receiptLogs]);
      return kind===0?body:Uint8Array.from([kind,...body]);
    };
    const firstGas=reverse?callGas:createGas;
    const firstReceipt=receipt(firstGas,undefined,[],1,ordered[0].kind);
    const secondReceipt=receipt(total,bloom,logs,reverted?0:1,ordered[1].kind);
    const receiptsRoot=await orderedRoot([firstReceipt,secondReceipt]);
    const child=seed.childHeader.map(bytes);
    child[0]=bytes(parentHash);child[3]=bytes(post.stateRoot);
    child[4]=bytes(transactionRoot);child[5]=bytes(receiptsRoot);
    child[6]=bloom;child[10]=nat(total);
    // The trie values are raw envelopes, but the block list contains an
    // actual nested RLP list for legacy and a byte string for typed txs.
    const encode=header=>hex(RLP.encode([header,ordered.map(x=>x.member),[],[]]));
    const expected={status:'beacon-prelude-withdrawals-bound-checked',stateRoot:post.stateRoot,
      transactionRoot,receiptsRoot,logsBloom:hex(child[6]),withdrawalsRoot:hex(child[16]),receipts:2};
    const request={schemaVersion:7,parentHeaderRlp:hex(parentRlp),blockRlp:encode(child),
      expectedParentHash:parentHash,blockHash:hex(keccak(RLP.encode(child))),
      transactionFuels:['1000','1000'],accounts:witness.accounts};
    cases.push({id,request,expected});
    roots.push(expected);
    // EIP-4895: credits are applied after all transactions, in Gwei.
    // Two withdrawals target the newly created contract; the third funds
    // the caller. All accounts are covered by the original parent proof.
    {
      const credits=[[1,1n],[3,2n],[3,3n]];
      const ws=credits.map(([i,amount],j)=>[nat(100+j),nat(200+j),
        fixed(BigInt(final[i].address),20),nat(amount)]);
      const wr=await orderedRoot(ws.map(w=>RLP.encode(w)));
      assert.notEqual(wr,hex(child[16]));
      const credited=structuredClone(final);
      for(const [i,amount] of credits)
        credited[i].balance=String(BigInt(credited[i].balance)+amount*1000000000n);
      assert.equal(BigInt(credited[1].balance)-BigInt(final[1].balance),1000000000n);
      assert.equal(BigInt(credited[3].balance),5000000007n);
      const creditedState=await buildStateWitness(credited);
      await checkStateWitness(creditedState,credited);
      assert.notEqual(creditedState.stateRoot,post.stateRoot);
      const h=child.map(x=>x.slice());
      h[3]=bytes(creditedState.stateRoot);h[16]=bytes(wr);
      const wire=(header,withdrawals)=>hex(RLP.encode([header,ordered.map(x=>x.member),[],withdrawals]));
      const funded={...request,blockRlp:wire(h,ws),blockHash:hex(keccak(RLP.encode(h)))};
      cases.push({id:id+'-withdrawals-after-execution',request:funded,
        expected:{...expected,stateRoot:creditedState.stateRoot,withdrawalsRoot:wr}});
      const noCredit=h.map(x=>x.slice());noCredit[3]=child[3];
      cases.push({id:id+'-withdrawals-not-credited',request:{...funded,
        blockRlp:wire(noCredit,ws),blockHash:hex(keccak(RLP.encode(noCredit)))},
        expected:{status:'commitment-refused',reason:'stateRootMismatch'}});
      const reordered=[ws[1],ws[0],ws[2]];
      assert.notEqual(await orderedRoot(reordered.map(w=>RLP.encode(w))),wr);
      cases.push({id:id+'-withdrawals-reordered',request:{...funded,blockRlp:wire(h,reordered)},
        expected:{status:'withdrawal-refused',reason:'withdrawalRootMismatch'}});
      // Even a withdrawal sufficient to fund the transaction may not
      // make an underfunded sender admissible at the transaction step.
      const low=structuredClone(initial);low[1].balance='1';
      assert(1n<300000n && 1n+1000000000n>=300000n);
      const lowWitness=await buildStateWitness(low);
      await checkStateWitness(lowWitness,low);
      assert.notEqual(lowWitness.stateRoot,witness.stateRoot);
      const lowParent=parent.map(x=>x.slice());lowParent[3]=bytes(lowWitness.stateRoot);
      const lowParentRlp=RLP.encode(lowParent),lowParentHash=hex(keccak(lowParentRlp));
      const lowChild=h.map(x=>x.slice());lowChild[0]=bytes(lowParentHash);
      cases.push({id:id+'-withdrawal-cannot-fund-upfront',request:{...funded,
        parentHeaderRlp:hex(lowParentRlp),expectedParentHash:lowParentHash,accounts:lowWitness.accounts,
        blockRlp:wire(lowChild,ws),blockHash:hex(keccak(RLP.encode(lowChild)))},
        expected:{status:'rejected',index:reverse?0:1,reason:'insufficient-upfront-balance'}});
    }
    // A witness of nonmembership differs from an omitted witness. Exercise
    // both at the full Cancun block wire, including the 16-record boundary.
    if(!withLog&&!withStorage&&!reverts&&!mixed&&!accessCopies) {
      const recipient=0n;
      assert(!initial.some(x=>BigInt(x.address)===recipient));
      const absent=record(recipient,false,0,0);
      const extended=await buildStateWitness([...initial,absent]);
      await checkStateWitness(extended,[...initial,absent]);
      assert.equal(extended.stateRoot,witness.stateRoot);
      const ws=Array.from({length:16},(_,i)=>[nat(200+i),nat(300+i),
        fixed(recipient,20),nat(i+1)]);
      const totalCredit=ws.reduce((sum,w)=>sum+bytesToBigInt(w[3])*1000000000n,0n);
      assert.equal(totalCredit,136000000000n);
      const credited=[...final,record(recipient,true,totalCredit,0)];
      const next=await buildStateWitness(credited);
      await checkStateWitness(next,credited);
      assert.notEqual(next.stateRoot,post.stateRoot);
      const h=child.map(x=>x.slice());h[3]=bytes(next.stateRoot);
      const wr=await orderedRoot(ws.map(w=>RLP.encode(w)));h[16]=bytes(wr);
      const wire=(header,withdrawals)=>hex(RLP.encode([header,ordered.map(x=>x.member),[],withdrawals]));
      const admitted={...request,accounts:extended.accounts,
        blockRlp:wire(h,ws),blockHash:hex(keccak(RLP.encode(h)))};
      cases.push({id:id+'-withdrawals-create-proven-absent',request:admitted,
        expected:{...expected,stateRoot:next.stateRoot,withdrawalsRoot:wr}});
      cases.push({id:id+'-withdrawals-omitted-recipient-witness',request:{...admitted,accounts:witness.accounts},
        expected:{status:'indeterminate',reason:'withdrawalStateUnavailable'}});
      const wrong=h.map(x=>x.slice());wrong[3]=child[3];
      cases.push({id:id+'-withdrawals-missing-new-account-root',request:{...admitted,
        blockRlp:wire(wrong,ws),blockHash:hex(keccak(RLP.encode(wrong)))},
        expected:{status:'commitment-refused',reason:'stateRootMismatch'}});
      const over=[...ws,[nat(216),nat(316),fixed(recipient,20),nat(17)]];
      cases.push({id:id+'-withdrawals-over-count',request:{...admitted,blockRlp:wire(h,over)},
        expected:{status:'withdrawal-wire-refused',reason:'withdrawal-rlp:count'}});
    }
    // Replaying identical signed bytes cannot reset the sender nonce.
    // Include a later malformed inner envelope: outer typed transport is
    // valid, but it must not mask the earlier semantic refusal.
    const malformedLater={raw:bytes('02c0'),member:bytes('02c0')};
    const duplicateRows=[
      ['duplicate-first-nonce',[ordered[0],ordered[0]],1],
      ['duplicate-before-malformed',[ordered[0],ordered[0],malformedLater],1],
      ['duplicate-second-nonce',[...ordered,ordered[1]],2]
    ];
    for(const [suffix,entries,index] of duplicateRows) {
      const changed=child.map(x=>x.slice());
      changed[4]=bytes(await orderedRoot(entries.map(x=>x.raw)));
      assert.notEqual(hex(changed[4]),transactionRoot);
      const mutated={...request,
        blockRlp:hex(RLP.encode([changed,entries.map(x=>x.member),[],[]])),
        blockHash:hex(keccak(RLP.encode(changed))),
        transactionFuels:entries.map(()=> '1000')};
      assert.notEqual(mutated.blockHash,request.blockHash);
      assert.equal(mutated.parentHeaderRlp,request.parentHeaderRlp);
      assert.equal(mutated.accounts,request.accounts);
      cases.push({id:id+'-'+suffix,request:mutated,
        expected:{status:'rejected',index,reason:'invalid-sender-nonce'}});
    }
    // A validly hashed child header must bind actual settlement, not merely
    // an arbitrary state trie. Keep all other commitments and raw inputs.
    const baseFee=bytesToBigInt(child[15]);
    assert.equal(baseFee,2n);
    const wrongSettlements=[
      ['creator-nonce-not-advanced',0,'nonce','0'],
      ['caller-nonce-not-advanced',1,'nonce','0'],
      ['creator-gas-not-debited',0,'balance',String(balance-7n)],
      ['caller-gas-not-debited',1,'balance',String(balance)],
      ['beneficiary-credited-base-fee',2,'balance',String(11n+total*(1n+baseFee))],
      ['creation-endowment-not-credited',3,'balance','0']
    ];
    for(const [suffix,account,field,value] of wrongSettlements) {
      const wrong=structuredClone(final);
      assert.notEqual(wrong[account][field],value);
      wrong[account][field]=value;
      assert.equal(new Set(wrong.map(x=>x.address)).size,wrong.length);
      const alternative=await buildStateWitness(wrong);
      await checkStateWitness(alternative,wrong);
      assert.notEqual(alternative.stateRoot,post.stateRoot);
      const changed=child.map(x=>x.slice());
      changed[3]=bytes(alternative.stateRoot);
      assert.deepEqual(changed.filter((_,i)=>i!==3),child.filter((_,i)=>i!==3));
      const mutated={...request,blockRlp:encode(changed),blockHash:hex(keccak(RLP.encode(changed)))};
      assert.notEqual(mutated.blockHash,request.blockHash);
      assert.equal(mutated.accounts,request.accounts);
      assert.equal(mutated.parentHeaderRlp,request.parentHeaderRlp);
      cases.push({id:id+'-'+suffix,request:mutated,
        expected:{status:'commitment-refused',reason:'stateRootMismatch'}});
    }
    // Bind each receipt field to the actual ordered execution, not just
    // to a syntactically valid independently hashed trie.
    const secondGas=reverse?createGas:callGas;
    assert(firstGas>0n && secondGas>0n && firstGas+secondGas===total);
    const secondKind=ordered[1].kind, secondStatus=reverted?0:1;
    const badSecond=[
      ['noncumulative-second-gas',receipt(secondGas,bloom,logs,secondStatus,secondKind)],
      ['wrong-second-receipt-kind',receipt(total,bloom,logs,secondStatus,(secondKind+1)%3)]
    ];
    // The existing reverted LOG1 case already has a false-success control.
    if(!(reverted&&withLog))
      badSecond.push(['inverted-second-status',receipt(total,bloom,logs,1-secondStatus,secondKind)]);
    assert.equal(new Set(badSecond.map(([,r])=>hex(r))).size,badSecond.length);
    for(const [suffix,badReceipt] of badSecond) {
      assert.notEqual(hex(badReceipt),hex(secondReceipt));
      const badRoot=await orderedRoot([firstReceipt,badReceipt]);
      assert.notEqual(badRoot,receiptsRoot);
      const changed=child.map(x=>x.slice());changed[5]=bytes(badRoot);
      const mutated={...request,blockRlp:encode(changed),blockHash:hex(keccak(RLP.encode(changed)))};
      assert.notEqual(mutated.blockHash,request.blockHash);
      cases.push({id:id+'-'+suffix,request:mutated,
        expected:{status:'commitment-refused',reason:'receiptRootMismatch'}});
    }
    // A different canonical header gas total is not a hash error.
    // Keep the transaction, receipt and state roots unchanged.
    {
      const changed=child.map(x=>x.slice());changed[10]=nat(total+1n);
      assert(total+1n<bytesToBigInt(child[9]));
      const mutated={...request,blockRlp:encode(changed),blockHash:hex(keccak(RLP.encode(changed)))};
      assert.notEqual(mutated.blockHash,request.blockHash);
      cases.push({id:id+'-wrong-header-gas-total',request:mutated,
        expected:{status:'rejected',index:null,reason:'execution-gas-total-mismatch'}});
    }
    if(mixed) {
      // Commit a structurally plausible receipt trie with the first receipt
      // encoded using the other envelope kind. The block hash is updated.
      const wrongKind=ordered[0].kind===0?1:0;
      const wrongReceipt=receipt(firstGas,undefined,[],1,wrongKind);
      const wrongRoot=await orderedRoot([wrongReceipt,secondReceipt]);
      assert.notEqual(wrongRoot,receiptsRoot);
      const changed=child.map(x=>x.slice());changed[5]=bytes(wrongRoot);
      const mutated={...request,blockRlp:encode(changed),blockHash:hex(keccak(RLP.encode(changed)))};
      assert.notEqual(mutated.blockHash,request.blockHash);
      cases.push({id:id+'-wrong-receipt-kind',request:mutated,
        expected:{status:'commitment-refused',reason:'receiptRootMismatch'}});
    }
    if(accessCopies) {
      const wrongTotals=[];
      if(!reverse) wrongTotals.push(['charged-cold-slot',total+2100n]);
      if(accessCopies===2) wrongTotals.push(['deduplicated-intrinsic',total-4300n]);
      for(const [suffix,wrongTotal] of wrongTotals) {
        const wrongFirst=reverse?receipt(firstGas+wrongTotal-total,undefined,[],1,ordered[0].kind):firstReceipt;
        const wrongSecond=receipt(wrongTotal,bloom,logs,reverted?0:1,ordered[1].kind);
        const wrongRoot=await orderedRoot([wrongFirst,wrongSecond]);
        assert.notEqual(wrongRoot,receiptsRoot);
        const changed=child.map(x=>x.slice());changed[5]=bytes(wrongRoot);
        const mutated={...request,blockRlp:encode(changed),blockHash:hex(keccak(RLP.encode(changed)))};
        assert.notEqual(mutated.blockHash,request.blockHash);
        cases.push({id:id+'-'+suffix,request:mutated,expected:{status:'commitment-refused',reason:'receiptRootMismatch'}});
      }
    }
    if(withStorage) {
      // Commit the opposite slot value in an otherwise identical authenticated poststate.
      const wrong=structuredClone(final);
      if(clearStorage) wrong[3].storage=final[3].storage.length?[]:[{key:'2',value:'42'}];
      else wrong[3].storage[0].value=final[3].storage[0].value==='42'?'43':'42';
      const incorrect=await buildStateWitness(wrong);
      await checkStateWitness(incorrect,wrong);
      assert.notEqual(incorrect.stateRoot,post.stateRoot);
      const changed=child.map(x=>x.slice());changed[3]=bytes(incorrect.stateRoot);
      const mutated={...request,blockRlp:encode(changed),blockHash:hex(keccak(RLP.encode(changed)))};
      assert.notEqual(mutated.blockHash,request.blockHash);
      cases.push({id:id+'-wrong-slot-value',request:mutated,expected:{status:'commitment-refused',reason:'stateRootMismatch'}});
    }
    if(clearStorage&&!reverse&&(!reverts||accessCopies)) {
      // Validly hashed receipt trie that omits a successful refund, or
      // incorrectly retains the refund from a reverted warm deletion.
      const incorrectTotal=reverts?total-clearRefund:total+clearRefund;
      const badRoot=await orderedRoot([firstReceipt,receipt(incorrectTotal,undefined,[],reverted?0:1,ordered[1].kind)]);
      assert.notEqual(badRoot,receiptsRoot);
      const changed=child.map(x=>x.slice());changed[5]=bytes(badRoot);
      const mutated={...request,blockRlp:encode(changed),blockHash:hex(keccak(RLP.encode(changed)))};
      assert.notEqual(mutated.blockHash,request.blockHash);
      cases.push({id:id+(reverts?'-retained-revert-refund':'-missing-refund-receipt'),request:mutated,expected:{status:'commitment-refused',reason:'receiptRootMismatch'}});
    }
    if(reverted&&withLog) {
      // Two plausible but invalid receipt commitments: success despite REVERT,
      // and a failed receipt that still commits the discarded log and bloom.
      assert.equal(emitted.length,1);
      assert(emittedBloom.some(x=>x!==0));
      for(const [suffix,badReceipt] of [['false-success',receipt(total)],
        ['leaked-log',receipt(total,emittedBloom,emitted,0)]]) {
        const changed=child.map(x=>x.slice());
        const badRoot=await orderedRoot([firstReceipt,badReceipt]);
        assert.notEqual(badRoot,receiptsRoot);
        changed[5]=bytes(badRoot);
        const mutated={...request,blockRlp:encode(changed),blockHash:hex(keccak(RLP.encode(changed)))};
        assert.notEqual(mutated.blockHash,request.blockHash);
        cases.push({id:id+'-'+suffix,request:mutated,expected:{status:'commitment-refused',reason:'receiptRootMismatch'}});
      }
    }
    for(const [index,reason] of [[3,'stateRootMismatch'],[4,'transactionRootMismatch'],
      [5,'receiptRootMismatch'],[6,'logsBloomMismatch']]) {
      const changed=child.map(x=>x.slice());changed[index][0]^=1;
      const mutated={...request,blockRlp:encode(changed),blockHash:hex(keccak(RLP.encode(changed)))};
      assert.notEqual(mutated.blockHash,request.blockHash);
      cases.push({id:id+'-'+reason,request:mutated,expected:{status:'commitment-refused',reason}});
    }
  }
  for(const field of ['stateRoot','transactionRoot','receiptsRoot'])
    assert.notEqual(roots[0][field],roots[1][field],field+' must bind order');
  if(withLog&&!reverts) {
    assert.notEqual(roots[0].logsBloom,roots[1].logsBloom);
    assert.equal(roots[1].logsBloom,'00'.repeat(256));
  } else for(const root of roots) assert.equal(root.logsBloom,'00'.repeat(256));
  console.log(JSON.stringify({orderedCreationWireRoots:roots,withLog,reverts,withStorage,clearStorage}));
}

const cases=makeCases(f3,f7);
// Keep dependency-free static selftest; full CI runs dynamic cases as well.
if(!(args.length===1&&args[0]==='--selftest')) {
  await appendOrderedCreationCases(cases,f3);
  await appendOrderedCreationCases(cases,f3,true);
  await appendOrderedCreationCases(cases,f3,true,true);
  await appendOrderedCreationCases(cases,f3,false,false,true);
  await appendOrderedCreationCases(cases,f3,false,true,true);
  await appendOrderedCreationCases(cases,f3,false,false,true,true);
  await appendOrderedCreationCases(cases,f3,false,true,true,true);
  await appendOrderedCreationCases(cases,f3,false,false,false,false,[0,1]);
  await appendOrderedCreationCases(cases,f3,false,false,false,false,[1,0]);
  if(cases.length!==547)throw Error('retained native inventory');
  await appendOrderedCreationCases(cases,f3,false,false,true,false,[2,1],1);
  await appendOrderedCreationCases(cases,f3,false,false,true,false,[2,1],2);
  if(cases.length!==647)throw Error('warm access-list native inventory');
  await appendOrderedCreationCases(cases,f3,false,false,true,true,[2,1],1);
  await appendOrderedCreationCases(cases,f3,false,true,true,true,[2,1],1);
  if(cases.length!==747)throw Error('warm deletion refund native inventory');
}
if(new Set(cases.map(c=>c.id)).size!==cases.length)throw Error("duplicate case ID");
const verification={comparator:selftest(cases),runner:runnerSelftest(cases)};
console.log(JSON.stringify(verification));
if(!(args.length===1&&args[0]==="--selftest")){
  if(args.length!==3||!(/^[a-f0-9]{64}$/.test(args[1]))||!(/^[a-f0-9]{40}$/.test(args[2])))throw Error("usage: node creation-regression.mjs --selftest OR node creation-regression.mjs /path/to/binary independently-recorded-binary-sha256 claimed-source-head");
  const binary=resolve(args[0]);
  const digest=createHash("sha256").update(readFileSync(binary)).digest("hex");
  if(digest!==args[1])throw Error("binary digest mismatch");
  console.log(JSON.stringify({binarySha256:digest,claimedSourceHead:args[2],sourceAssociation:"caller-supplied; independently validate build record"}));
  const dir=mkdtempSync(join(tmpdir(),"creation-regression-"));
  const path=join(dir,"request.json");
  try{
    const result=runCases(cases,c=>{
      writeFileSync(path,JSON.stringify(c.request));
      return spawnSync(binary,["--dangerously-enable-unverified-keccak","--dangerously-enable-unverified-secp256k1","--full-cancun-block",path],{encoding:"utf8",timeout:240000,killSignal:"SIGKILL",maxBuffer:33554432});
    },x=>console.log(JSON.stringify({nativeCasePassed:x.id,nativeCheckedSoFar:x.checked})));
    console.log(JSON.stringify({nativeChecked:result.checked,nativeExpected:result.expected,binarySha256:digest,claimedSourceHead:args[2]}));
  }finally{rmSync(dir,{recursive:true,force:true});}
}
