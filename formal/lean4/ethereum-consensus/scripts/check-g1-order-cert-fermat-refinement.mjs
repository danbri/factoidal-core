// Test-only finite model; not Lean execution or client code.
import assert from 'node:assert/strict';
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function prime(d){for(let j=2;j*j<=d;j++)if(d%j===0)return false;return true}
const n=Array(7).fill(0);
for(let d=2;d<=50;d++){
  const p=prime(d);let f=1;
  for(let x=1;x<d;x++)f=f*x%d;
  n[0]++;
  if(p){assert.equal(gcd(d,f),1);n[1]++}
  for(let c=0;c<d;c++){
    const g=gcd(c,d);
    for(let x=0;x<d;x++)for(let y=0;y<d;y++){
      const same=x*c%d===y*c%d;
      if(g===1){assert.equal(same,x===y);n[2]++}
      else if(same&&x!==y)n[3]++;
    }
  }
  for(let a=0;a<2*d;a++){
    let r=1, end=1;
    for(let j=0;j<d-1;j++)end=end*a%d;
    for(let k=1;k<=d;k++){
      r=r*a%d;
      if(r!==1)continue;
      n[4]++;
      if(p){assert.equal(end,1);n[5]++}
      else if(end!==1)n[6]++;
    }
  }
}
assert.deepEqual(n,[49,15,984114,96274,10108,2400,4920]);
console.log(JSON.stringify({moduli:n[0],primeProducts:n[1],coprimeComparisons:n[2],noncoprimeCollisions:n[3],residueOne:n[4],primeFermat:n[5],compositeCounterexamples:n[6]}));
