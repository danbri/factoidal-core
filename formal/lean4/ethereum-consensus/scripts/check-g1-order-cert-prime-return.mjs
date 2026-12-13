// Development-only finite shift-law falsification checks.
import assert from 'node:assert/strict';
let rows=0, good=0, reject=0, primeAccept=0, compositeCounter=0, mutation=0;
for(let n=2;n<=7;n++){
  const prime=Array.from({length:n-2},(_,i)=>i+2).every(d=>n%d!==0);
  const k=Math.min(n,4);
  for(let code=0;code<k**n;code++){
    let z=code; const a=Array.from({length:n},()=>{const v=z%k;z=Math.floor(z/k);return v});
    rows++;
    const f=i=>a[i%n];
    let shift=true;
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)
      if((f(i+j)===f(j))!==(f(i)===f(0)))shift=false;
    const nontrivial=f(1)!==f(0), distinct=new Set(a).size===n;
    if(shift&&nontrivial){
      good++;
      let m=1;while(f(m)!==f(0))m++;
      assert.equal(n%m,0);
      if(prime){assert.ok(distinct);primeAccept++}
      else if(!distinct)compositeCounter++;
    }else reject++;
    if(prime&&nontrivial&&!distinct&&!shift)mutation++;
  }
}
assert.deepEqual([rows,good,reject,primeAccept,compositeCounter,mutation],[21791,80,21711,8,48,13068]);
// Larger primes have valid injective examples, beyond the four-label exhaustive alphabet.
for(const n of [5,7,11,13,17,19,23,29,31]){
  const f=i=>i%n;
  assert.equal(f(n),f(0));assert.notEqual(f(1),f(0));
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    assert.equal(f(i+j)===f(j),f(i)===f(0));
    assert.equal(f(i)===f(j),i===j);
  }
}
console.log(JSON.stringify({rows,good,reject,primeAccept,compositeCounter,mutation,additionalPrimeExamples:9}));
