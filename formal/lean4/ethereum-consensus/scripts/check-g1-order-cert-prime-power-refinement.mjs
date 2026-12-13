// Test-only independent bounded factor and witness model; not runtime code.
import assert from 'node:assert/strict';
function run(assert) {
 const c={factors:0,accepted:0,composite:0,omittedReduced:0,omittedDivisor:0,witness:0,conditional:0};
 const prime=q=>q>1&&!Array.from({length:q-2},(_,i)=>i+2).some(t=>q%t===0);
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 const pow=(a,e,d)=>Number(BigInt(a)**BigInt(e)%BigInt(d));
 for(let N=1;N<=96;N++)for(let m=1;m<=N;m++)if(N%m===0)
  for(let q=2;q<=17;q++)for(let e=1;e<=4;e++){
   const z=q**e;if(N%z)continue;c.factors++;
   const short=Math.floor(N/q)%m!==0;
   if(short&&prime(q)){assert(gcd(q,N/m)===1&&m%z===0);c.accepted++;}
   if(short&&!prime(q)&&m%z)c.composite++;
   if(prime(q)&&!short&&m%z)c.omittedReduced++;
  }
 for(let N=2;N<=48;N++)for(let m=1;m<=N;m++)if(N%m===0)
  for(let q=2;q<=17;q++)if(prime(q)&&Math.floor(N/q)%m!==0)
   for(let e=1;e<=4;e++){const z=q**e;if(N%z&&m%z)c.omittedDivisor++;}
 for(let n=2;n<=48;n++)for(let q=2;q<=n;q++)if(prime(q))for(let a=1;a<n;a++){
  if(pow(a,n-1,n)!==1||gcd(pow(a,Math.floor((n-1)/q),n)+n-1,n)!==1)continue;
  for(let d=2;d<=n;d++)if(n%d===0){
   let m=0,v=1;for(let j=1;j<n;j++){v=v*a%d;if(v===1){m=j;break;}}
   assert(m>0);
   for(let e=1;e<=4;e++){
    const z=q**e;if((n-1)%z)continue;
    assert(m%z===0);c.witness++;
    if(pow(a,d-1,d)===1){assert((d-1)%z===0);c.conditional++;}
   }
  }
 }
 return c;
}
const counts=run(assert);
assert.deepEqual(counts,{"factors":2127,"accepted":455,"composite":267,"omittedReduced":612,"omittedDivisor":2922,"witness":592,"conditional":592});
console.log(JSON.stringify(counts));
