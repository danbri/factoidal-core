// Test-only arithmetic models; not the Lean runtime.
import assert from 'node:assert/strict';
const c={lists:0,permutations:0,mapped:0,accepted:0,wrong_exponent:0,dropped_factor:0,canonical:0,canonical_permutations:0,canonical_conclusions:0};
const mod=(x,d)=>d===0n?x:x%d;
const prod=xs=>xs.reduce((p,x)=>p*x,1n);
const eqset=(xs,ys)=>xs.map(String).sort().join(",")===ys.map(String).sort().join(",");
const gcd=(x,y)=>{while(y){[x,y]=[y,x%y]}return x;};
for(let l=0;l<5;l++)for(let i=0;i<4**l;i++){
 const xs=Array.from({length:l},(_,j)=>BigInt(Math.floor(i/4**j)%4));
 const p=prod(xs);
 c.lists++;assert(p===prod([...xs].reverse())&&p===prod(xs.slice(1).concat(xs.slice(0,1))));c.permutations+=2;
 for(let a=0n;a<9n;a++)for(let d=0n;d<16n;d++){
  const ys=xs.map(x=>mod(a*x,d));const lhs=mod(prod(ys),d),rhs=mod(a**BigInt(l)*p,d);
  assert.equal(lhs,rhs);c.mapped++;
  if(eqset(xs,ys)){assert.equal(rhs,mod(p,d));c.accepted++}
  c.wrong_exponent+=Number(lhs!==mod(a**BigInt(l+1)*p,d));
  if(l)c.dropped_factor+=Number(lhs!==mod(prod(ys.slice(0,-1)),d));
 }
}
for(let d=2n;d<=128n;d++){
 const xs=Array.from({length:Number(d-1n)},(_,j)=>BigInt(j+1));const p=prod(xs);
 for(let a=0n;a<d;a++){
  const ys=xs.map(x=>a*x%d);const isperm=eqset(xs,ys);assert.equal(isperm,gcd(a,d)===1n);c.canonical++;
  if(isperm){c.canonical_permutations++;assert.equal(a**(d-1n)*p%d,p%d);c.canonical_conclusions++}
 }
}
assert.deepEqual(c,{lists:341,permutations:682,mapped:49104,accepted:7488,wrong_exponent:6563,dropped_factor:11290,canonical:8255,canonical_permutations:5021,canonical_conclusions:5021});
console.log(JSON.stringify(c));
