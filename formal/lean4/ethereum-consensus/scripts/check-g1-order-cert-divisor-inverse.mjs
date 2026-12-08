// Test-only Euclidean oracle and exhaustive bounded residue-map checks.
import assert from 'node:assert/strict';
function inverse(c,d) {
  let [r,s,t,u]=[d,c,0,1];
  while(s!==0){const q=Math.floor(r/s); [r,s]=[s,r-q*s]; [t,u]=[u,t-q*u];}
  return r===1 ? ((t%d)+d)%d : null;
}
let cases=0, units=0, nonunits=0, missingControls=0;
for(let d=2;d<=128;d++)for(let c=0;c<d;c++){
  cases++;
  const i=inverse(c,d);
  const values=Array.from({length:d},(_,j)=>(j*c)%d);
  const witnesses=values.flatMap((v,j)=>v===1?[j]:[]);
  if(i===null){
    nonunits++; assert.equal(witnesses.length,0);
    assert(new Set(values).size<d);
    missingControls++;
  }else{
    units++; assert.deepEqual(witnesses,[i]);
    assert.equal(new Set(values).size,d);
    assert.equal((i*c)%d,1);
  }
}
assert.deepEqual([cases,units,nonunits,missingControls],[8255,5021,3234,3234]);
console.log(JSON.stringify({cases,units,nonunits,missingControls}));
