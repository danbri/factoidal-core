// Development-only arithmetic certificate; not a protocol implementation.
// The mathematical implication still needs Lean field/group/reduction proofs.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

const p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaabn;
const r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n;
const g = [0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bbn,
  0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1n];
const sha = x => createHash('sha256').update(x).digest('hex');
const source = readFileSync(process.argv[2] ?? new URL('../G1PublicKey.lean', import.meta.url));
assert.equal(sha(source), 'e02d51ad55adbeff5f960e63253fc56384f0f44ffcaf611a53f8ea0d22c09255');
for (const [name, value] of [['modulus', p], ['order', r]]) {
  const m = source.toString().match(new RegExp(`def ${name} : Nat :=\\s*(0x[0-9a-f]+)`));
  assert(m); assert.equal(BigInt(m[1]), value);
}
function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
function trace(n,k,point) {
  const f = x => (x%n+n)%n;
  let unitChecks=0;
  function unit(x) { assert.equal(gcd(f(x),n),1n,'non-unit'); unitChecks++; }
  function inv(x) {
    unit(x);
    let [a,b,u,v]=[n,f(x),0n,1n];
    while(b) { const q=a/b; [a,b,u,v]=[b,a-q*b,v,u-q*v]; }
    return f(u);
  }
  assert(n>3n && gcd(n,1728n)===1n && k>0n);
  assert(point.every(x=>x>=0n&&x<n) && f(point[1]**2n-point[0]**3n-4n)===0n);
  const O=[0n,1n,0n];
  function dbl([x,y,z]) {
    if(z===0n||y===0n)return O;
    unit(z);unit(y);
    const a=f(x*x), b=f(y*y), c=f(b*b), d=f(4n*x*b), e=f(3n*a);
    const X=f(e*e-2n*d);
    return [X,f(e*(d-X)-8n*c),f(2n*y*z)];
  }
  function mixed([x,y,z],[u,v]) {
    if(z===0n)return [u,v,1n];
    unit(z);
    const U=f(u*z*z), S=f(v*z*z*z), h=f(U-x), t=f(S-y);
    if(h===0n) {
      if(t===0n)return dbl([x,y,z]);
      unit(t);assert.equal(f(S+y),0n);return O;
    }
    unit(h);
    const hh=f(h*h),hhh=f(h*hh),V=f(x*hh),X=f(t*t-hhh-2n*V);
    return [X,f(t*(V-X)-y*hhh),f(z*h)];
  }
  function affine([x,y,z]) {
    if(z===0n)return null;
    const zi=inv(z), X=f(x*zi**2n),Y=f(y*zi**3n);
    assert.equal(f(Y*Y-X*X*X-4n),0n);
    return [String(X),String(Y)];
  }
  let A=O;const rows=[];
  for(const bit of k.toString(2)) {
    A=dbl(A);affine(A); // check even intermediates, not only bit prefixes
    if(bit==='1') A=mixed(A,point);
    rows.push(affine(A));
  }
  return {rows,unitChecks,last:rows.at(-1)};
}
const actual=trace(p,r,g);
assert.equal(actual.last,null);
assert.equal(actual.rows.filter(x=>x===null).length,1);
assert.equal(actual.rows.length,255);
assert.equal(sha(JSON.stringify(actual.rows)),'a8709c8d7495288029d41a66b46bf0db0ba6f7054432f42f07fe893550842417');
// r > 2 floor(sqrt(p))+1 follows from (r-1)^2 > 4p.
assert((r-1n)**2n>4n*p);
const neg=[g[0],p-g[1]];
assert.deepEqual(trace(p,r-1n,g).last,neg.map(String));
assert.deepEqual(trace(p,r+1n,g).last,g.map(String));
assert.equal(trace(p,r,neg).last,null);
assert.notEqual(trace(p,r,[0n,2n]).last,null);
assert.throws(()=>trace(p,r,[g[0],g[1]+1n]));
assert.throws(()=>trace(9n,3n,[0n,2n]));
// A genuine order-three point modulo 35 satisfies the multiplication
// condition, but fails the required size inequality.
assert.equal(trace(35n,3n,[0n,2n]).last,null);
assert(!((3n-1n)**2n>4n*35n));
// On E mod 35, (21,5) lies on the curve; doubling divides by a non-unit.
assert.throws(()=>trace(35n,2n,[21n,5n]), /non-unit/);
console.log(JSON.stringify({prefixes:actual.rows.length,unitChecks:actual.unitChecks,traceSha256:sha(JSON.stringify(actual.rows)),controls:8,leanKernelChecked:false}));

// Exhaustive bounded reduction controls. The reference uses affine coordinates,
// exhaustive inverses in small prime fields and no projective formulas.
function isSmallPrime(n) {
  if(n<2n)return false;
  for(let d=2n;d*d<=n;d++)if(n%d===0n)return false;
  return true;
}
function primeFactors(n) {
  const out=[];
  for(let q=2n;q<=n;q++)if(n%q===0n&&isSmallPrime(q))out.push(q);
  return out;
}
function affineTrace(q,k,P) {
  const f=x=>(x%q+q)%q;
  function div(a,b) {
    for(let i=1n;i<q;i++)if(f(i*b)===1n)return f(a*i);
    throw Error('reference division by zero');
  }
  function add(A,B) {
    if(A===null)return B;
    if(B===null)return A;
    const [x,y]=A,[u,v]=B;
    if(x===u&&f(y+v)===0n)return null;
    const m=x===u?div(3n*x*x,2n*y):div(v-y,u-x);
    const X=f(m*m-x-u),Y=f(m*(x-X)-y);
    return [X,Y];
  }
  let A=null;const rows=[];
  for(const bit of k.toString(2)){
    A=add(A,A);
    if(bit==='1')A=add(A,P);
    rows.push(A===null?null:A.map(String));
  }
  return rows;
}
let moduli=0,compositeModuli=0,primeFields=0,points=0,attempted=0,
  accepted=0,refusedNonunit=0,reductions=0,prefixes=0,
  acceptedComposite=0;
for(let n=5n;n<=75n;n++){
  if(gcd(n,6n)!==1n)continue;
  moduli++;
  const factors=primeFactors(n),prime=isSmallPrime(n);
  if(prime){
    primeFields++;
    let count=1n;
    for(let x=0n;x<n;x++)for(let y=0n;y<n;y++)
      if((y*y-x*x*x-4n)%n===0n)count++;
    assert(count<=2n*n+1n);
  }else compositeModuli++;
  for(let x=0n;x<n;x++)for(let y=0n;y<n;y++){
    if((y*y-x*x*x-4n)%n!==0n)continue;
    points++;
    for(let k=1n;k<=16n;k++){
      attempted++;
      let result;
      try{result=trace(n,k,[x,y]);}
      catch(e){
        // A refusal is a distinct result, not a successful comparison.
        if(prime||!/non-unit/.test(String(e)))throw e;
        refusedNonunit++;continue;
      }
      accepted++;
      if(!prime)acceptedComposite++;
      for(const q of factors){
        const reduced=result.rows.map(A=>A===null?null:A.map(a=>String(BigInt(a)%q)));
        const reference=affineTrace(q,k,[x%q,y%q]);
        assert.deepEqual(reduced,reference);
        reductions++;prefixes+=reference.length;
      }
    }
  }
}
assert.equal(accepted+refusedNonunit,attempted);
assert(acceptedComposite>0&&refusedNonunit>0);
// A ring-nonzero tangent denominator can reduce to zero in just one field.
// This control exposes the unsound branch selection without a unit condition.
assert.equal(affineTrace(5n,2n,[1n,0n]).at(-1),null);
assert.notEqual(affineTrace(7n,2n,[0n,5n]).at(-1),null);
assert.throws(()=>trace(35n,2n,[21n,5n]),/non-unit/);
console.log(JSON.stringify({moduli,compositeModuli,primeFields,points,attempted,
  accepted,acceptedComposite,refusedNonunit,reductions,prefixes,
  branchControls:3,leanKernelChecked:false}));
