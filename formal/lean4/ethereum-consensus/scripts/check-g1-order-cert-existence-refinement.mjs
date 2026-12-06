// Test-only independent bounded period model; not protocol implementation.
import assert from 'node:assert/strict';
function run(assert) {
  const counts={bounds:0,hasPeriod:0,noPeriod:0,zeroBound:0,nonunitNoPeriod:0,nonminimal:0,falseExistence:0,witnessDivisors:0};
  const pow=(a,e,d)=>Number(BigInt(a)**BigInt(e)%BigInt(d));
  const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
  for(let d=2;d<=40;d++)for(let a=0;a<d;a++){
    let first=0,residue=1,last=0;
    const direct=Array.from({length:2*d+1},(_,e)=>pow(a,e,d));
    for(let b=0;b<=2*d;b++){
      if(b>0){residue=residue*a%d;if(residue===1){if(!first)first=b;last=b;}}
      const expected=direct.findIndex((v,i)=>i>0&&i<=b&&v===1);
      assert(first===(expected<0?0:expected));
      counts.bounds++;
      if(b===0)counts.zeroBound++;
      if(first){counts.hasPeriod++;assert(first<=b&&pow(a,first,d)===1);if(last!==first)counts.nonminimal++;}
      else{counts.noPeriod++;if(gcd(a,d)!==1)counts.nonunitNoPeriod++;if(direct[0]===1)counts.falseExistence++;}
    }
  }
  for(let n=2;n<=48;n++)for(let q=2;q<=n;q++)for(let a=1;a<n;a++){
    if(pow(a,n-1,n)!==1||gcd(pow(a,Math.floor((n-1)/q),n)+n-1,n)!==1)continue;
    for(let d=2;d<=n;d++)if(n%d===0){
      let m=0,v=1;for(let j=1;j<n;j++){v=v*a%d;if(v===1){m=j;break;}}
      assert(m>0&&m<=n-1&&pow(a,m,d)===1);
      for(let j=1;j<m;j++)assert(pow(a,j,d)!==1);
      assert((n-1)%m===0&&Math.floor((n-1)/q)%m!==0);
      counts.witnessDivisors++;
    }
  }
  assert(counts.nonminimal>0&&counts.falseExistence>0&&counts.nonunitNoPeriod>0&&counts.witnessDivisors>0);
  return counts;
}
const counts=run(assert);
assert.deepEqual(counts,{"bounds":45097,"hasPeriod":22402,"noPeriod":22695,"zeroBound":819,"nonunitNoPeriod":18388,"nonminimal":18095,"falseExistence":22695,"witnessDivisors":9707});
console.log(JSON.stringify(counts));
