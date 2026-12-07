// Test only: bounded natural modular power and an independent repeated-product orbit.
import assert from 'node:assert/strict';
function pow(a,e,d) {
  let x=BigInt(a), y=1n, k=BigInt(e), p=BigInt(d);
  while(k){if(k&1n)y=y*x%p;x=x*x%p;k>>=1n;}return Number(y%p);
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
let counts={periods:0,exponents:0,witnessDivisors:0,nonminimal:0,wrongOrder:0};
for(let d=2;d<=64;d++)for(let a=0;a<d;a++){
  let v=1,m=0;
  for(let j=1;j<=d;j++){v=v*a%d;if(v===1){m=j;break;}}
  if(!m){assert.notEqual(gcd(a,d),1);continue;}
  counts.periods++;
  for(let e=0;e<=2*d;e++){
    let p=pow(a,e,d);
    assert.equal(p===1,e%m===0);counts.exponents++;
    if(e===m && pow(a,2*m,d)===1 && e%(2*m)!==0)counts.nonminimal++;
    if((p===1)!==(e%(m+1)===0))counts.wrongOrder++;
  }
}
for(let n=2;n<=64;n++)for(let q=2;q<=n;q++)for(let a=1;a<n;a++){
  if(pow(a,n-1,n)!==1||gcd(pow(a,Math.floor((n-1)/q),n)+n-1,n)!==1)continue;
  for(let d=2;d<=n;d++)if(n%d===0){
    let v=1,m=0;
    for(let j=1;j<=d;j++){v=v*a%d;if(v===1){m=j;break;}}
    assert(m>0);assert.equal((n-1)%m,0);assert.notEqual(Math.floor((n-1)/q)%m,0);
    counts.witnessDivisors++;
  }
}
assert(counts.nonminimal>0 && counts.wrongOrder>0 && counts.witnessDivisors>0);
console.log(JSON.stringify(counts));
