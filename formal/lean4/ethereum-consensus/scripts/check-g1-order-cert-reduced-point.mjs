// Development-only arithmetic model; not runtime field logic.
import assert from 'node:assert/strict';
const gcd=(a,b)=>{while(b) [a,b]=[b,a%b]; return a;};
let finite=0, infinity=0, doubling=0, zMutations=0, yMutations=0;
for(let n=2;n<=30;n++) for(let d=2;d<=n;d++) {
  if(n%d) continue;
  const mul=(a,b,m)=>a*b%m;
  const curve=(x,y,z,m)=>{
    const zz=mul(z,z,m);
    return mul(y,y,m)===(mul(mul(x,x,m),x,m)+mul(4, mul(zz,mul(zz,zz,m),m),m))%m;
  };
  assert.equal(0%d,0); infinity++;
  for(let z=1;z<n;z++) for(let x=0;x<n;x++) for(let y=0;y<n;y++) {
    if(!curve(x,y,z,n)) continue;
    assert.ok(curve(x%d,y%d,z%d,d));
    if(gcd(z,n)!==1) {if(z%d===0) zMutations++; continue;}
    assert.notEqual(z%d,0); finite++;
    if(y===0 || gcd(y,n)===1) {
      assert.equal(y===0,y%d===0); doubling++;
    } else if(y%d===0) yMutations++;
  }
}
assert.ok(zMutations>0 && yMutations>0);
console.log(JSON.stringify({finite,infinity,doubling,zMutations,yMutations}));
