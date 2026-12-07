// Development-only symbolic arithmetic checks for #1436; no runtime dependency.
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
const source = readFileSync(process.argv[2] ?? new URL('../G1PublicKey.lean', import.meta.url));
if (createHash('sha256').update(source).digest('hex') !== 'e02d51ad55adbeff5f960e63253fc56384f0f44ffcaf611a53f8ea0d22c09255') throw Error('source hash mismatch');
function checkIdentities(sourceText) {
  // Development algebra only. Sparse polynomials in Z[X,Y,Z,u,v].
  const check=(b,msg)=>{if(!b)throw Error(msg)};
  const zero=()=>new Map(), key=a=>a.join(","), exps=k=>k.split(",").map(Number);
  const term=(a,c)=>c===0n?zero():new Map([[key(a),c]]);
  const C=n=>term([0,0,0,0,0],BigInt(n));
  const variable=i=>term(Array.from({length:5},(_,j)=>Number(i===j)),1n);
  const insert=(a,k,c)=>{const v=(a.get(k)??0n)+c;if(v===0n)a.delete(k);else a.set(k,v)};
  const add=(...args)=>{const out=zero();for(const a of args)for(const [k,c] of a)insert(out,k,c);return out};
  const neg=a=>new Map([...a].map(([k,c])=>[k,-c]));
  const sub=(a,b)=>add(a,neg(b));
  const mul=(...args)=>args.reduce((a,b)=>{const out=zero();for(const [ka,ca] of a)for(const [kb,cb] of b){const ea=exps(ka),eb=exps(kb);insert(out,key(ea.map((e,i)=>e+eb[i])),ca*cb)}return out},C(1));
  const pow=(a,n)=>mul(...Array(n).fill(a));
  const [X,Y,Z,u,v]=Array.from({length:5},(_,i)=>variable(i));
  // Substitute even powers of Y and v using the two monic curve equations.
  // This is exact polynomial reduction over integers, not finite-field sampling.
  const rhsY=add(pow(X,3),mul(C(4),pow(Z,6)));
  const rhsv=add(pow(u,3),C(4));
  function reduce(a, mixed) {
    let out=zero();
    for(const [k,c] of a){
      const e=exps(k),y=Math.floor(e[1]/2),w=mixed?Math.floor(e[4]/2):0;
      e[1]-=2*y;e[4]-=2*w;
      out=add(out,mul(term(e,c),pow(rhsY,y),pow(rhsv,w)));
    }
    return out;
  }
  // Guards bind the independently written expressions below to the actual
  // repository formula shape. The caller also pins the full source bytes.
  for(const line of [
    "let d := mulF 4 (mulF p.x b)", "let e := mulF 3 a",
    "let x := subF (sq e) (mulF 2 d)",
    "let y := subF (mulF e (subF d x)) (mulF 8 c)",
    "⟨x, y, mulF 2 (mulF p.y p.z)⟩",
    "let u := mulF q.x zz","let s := mulF q.y (mulF zz p.z)",
    "let h := subF u p.x","let r := subF s p.y",
    "let hhh := mulF h hh","let v := mulF p.x hh",
    "let x := subF (subF (sq r) hhh) (mulF 2 v)",
    "let y := subF (mulF r (subF v x)) (mulF p.y hhh)",
    "⟨x, y, mulF p.z h⟩"
  ])check(sourceText.includes(line),"source formula changed: "+line);
  function dbl(mutation=0){
    const b=pow(Y,2),d=mul(C(mutation===1?5:4),X,b),e=mul(C(3),pow(X,2));
    const x=sub(pow(e,2),mul(C(2),d));
    const y=sub(mul(e,sub(d,x)),mul(C(mutation===2?7:8),pow(b,2)));
    return [x,y,mul(C(2),Y,Z),e];
  }
  function mixed(mutation=0){
    const h=sub(mul(u,pow(Z,2)),X),t=sub(mul(v,pow(Z,3)),Y);
    const H3=pow(h,3),V=mul(X,pow(h,2));
    const x=sub(sub(pow(t,2),H3),mul(C(mutation===1?3:2),V));
    const y=sub(mul(t,sub(V,x)),mul(Y,H3));
    return [x,y,mul(C(mutation===2?2:1),Z,h),t];
  }
  function residuals([x,y,z,n],isMixed){
    // Rational slopes: n/z. These equalities clear the original and
    // result projective denominators; they imply affine refinement only
    // when both Z and z are units in the relevant field.
    const oldXSum=isMixed?add(X,mul(u,pow(Z,2))):mul(C(2),X);
    const xRelation=sub(add(mul(x,pow(Z,2)),mul(oldXSum,pow(z,2))),mul(pow(n,2),pow(Z,2)));
    const yRelation=add(sub(mul(y,pow(Z,3)),mul(n,Z,sub(mul(X,pow(z,2)),mul(x,pow(Z,2))))),mul(Y,pow(z,3)));
    const curve=sub(sub(pow(y,2),pow(x,3)),mul(C(4),pow(z,6)));
    return [xRelation,yRelation,curve];
  }
  const result=[];
  for(const [name,f,m] of [["double",dbl,false],["mixed",mixed,true]]){
    const raw=residuals(f(),m);
    const sizes=raw.map(x=>x.size);
    const reduced=raw.map((x,i)=>i===2?reduce(x,m):x);
    check(reduced.every(x=>x.size===0),name+" polynomial identity failed");
    check(sizes[2]>0,name+" curve reduction vacuous");
    const controls=[];
    for(let k=1;k<=2;k++){
      const rs=residuals(f(k),m).map((x,i)=>i===2?reduce(x,m):x);
      const counts=rs.map(x=>x.size);
      check(counts.some(n=>n>0),name+" mutation survived");
      controls.push(counts);
    }
    result.push({name,rawTerms:sizes,reducedTerms:reduced.map(x=>x.size),mutationTerms:controls});
  }
  // Removing the curve hypotheses is not a valid closure identity.
  // Modulus/primality, zero branches and group laws are not checked here.
  return {identities:6,coefficientMutations:4,sourceFormulaGuards:14,results:result,leanKernelChecked:false};
}
console.log(JSON.stringify(checkIdentities(source.toString())));
