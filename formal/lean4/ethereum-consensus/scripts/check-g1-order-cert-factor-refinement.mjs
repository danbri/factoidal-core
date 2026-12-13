import assert from 'node:assert/strict';
const gcd=(a,b)=>b===0?a:gcd(b,a%b);
let counts={combine:0,missingCoprime:0,least:0,nonminimal:0,bound:0,weakBound:0};
const prime=n=>n>1&&Array.from({length:Math.floor(Math.sqrt(n))-1},(_,i)=>i+2).every(d=>n%d!==0);
for(let t=1;t<=120;t++)for(let u=1;u<=24;u++)for(let v=1;v<=24;v++){
 if(t%u||t%v)continue;
 if(gcd(u,v)===1){assert.equal(t%(u*v),0);counts.combine++;}
 else if(t%(u*v)!==0)counts.missingCoprime++;
}
for(let n=2;n<=500;n++){
 const ds=Array.from({length:n-1},(_,i)=>i+2).filter(d=>n%d===0);
 assert(prime(ds[0]));counts.least++;
 counts.nonminimal+=ds.slice(1).filter(d=>!prime(d)).length;
 for(let F=1;F<=n;F++){
  const premise=ds.filter(prime).every(d=>(d-1)%F===0);
  if(!premise)continue;
  if(n<F*F){assert(prime(n));counts.bound++;}
  else if(!prime(n))counts.weakBound++;
 }
}
assert(Object.values(counts).every(x=>x>0));
console.log(JSON.stringify(counts));
