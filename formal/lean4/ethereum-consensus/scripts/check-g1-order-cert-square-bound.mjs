// Development-only exhaustive check; no runtime dependency.
import assert from 'node:assert/strict';
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const prime=d=>{for(let a=2;a*a<=d;a++)if(d%a===0)return false;return d>1};
let pairs=0,equal=0,primeEqual=0,compositeControls=0,rootBuckets=0,threeControls=0,curveCounts=0;
for(let d=2;d<=100;d++){
 const p=prime(d), buckets=Array.from({length:d},()=>[]);
 for(let u=0;u<d;u++)buckets[u*u%d].push(u);
 for(let u=0;u<d;u++)for(let v=0;v<d;v++){
  pairs++;
  const same=u*u%d===v*v%d;
  assert.equal(same, ((u-v)*(u+v))%d===0);
  if(!same)continue;
  equal++;
  if(p){
   primeEqual++;
   if(u!==v)assert.equal(gcd(d,Math.abs(u-v)),1);
   assert(u===v||u+v===d);
  }else if(u!==v&&u+v!==d)compositeControls++;
 }
 for(const ys of buckets){
  rootBuckets++;
  if(p)assert(ys.length<=2);
  else if(ys.length>2)threeControls++;
 }
 // Direct enumeration, independently of bucket construction.
 let count=1;
 for(let x=0;x<d;x++)for(let y=0;y<d;y++)if(y*y%d===(x*x*x+4)%d)count++;
 assert.equal(count,1+Array.from({length:d},(_,x)=>buckets[(x*x*x+4)%d].length).reduce((a,b)=>a+b,0));
 if(p){assert(count<=2*d+1);curveCounts++;}
}
assert(compositeControls>0&&threeControls>0);
console.log(JSON.stringify({pairs,equal,primeEqual,compositeControls,rootBuckets,threeControls,curveCounts}));
