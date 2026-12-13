// Development-only test oracle: never imported by the client.
const run = function model(){
  const equal=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
  const pow=(a,k,d)=>{let z=1n;while(k){if(k%2n)z=z*a%d;a=a*a%d;k/=2n}return z;};
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const prod=(xs)=>xs.reduce((p,x)=>p*x,1n);
  let membership=0,exponents=0,accepted=0,permutations=0,products=0,nonunit=0,drop=0,dup=0,prime=0,composite=0;
  for(let d=2n;d<=90n;d++){
    const xs=Array.from({length:Number(d-1n)},(_,i)=>BigInt(i+1));
    const p=prod(xs);
    for(let x=0n;x<=d+1n;x++){if(xs.includes(x)!==(0n<x&&x<d))throw Error("membership");membership++}
    const isprime=xs.every(x=>x===1n||d%x!==0n);
    for(let a=0n;a<2n*d;a++){
      let found=false;
      for(let k=1n;k<=d;k++){exponents++;if(pow(a,k,d)===1n){found=true;break;}}
      const ys=xs.map(x=>a*x%d);
      const sorted=ys.slice().sort((x,y)=>x<y?-1:x>y?1:0);
      const perm=equal(sorted,xs);
      if(found!==(gcd(a,d)===1n)||perm!==found)throw Error("unit/permutation");
      if(!found){nonunit++;continue;}
      accepted++;if(isprime)prime++;else composite++;
      if(new Set(ys).size!==xs.length)throw Error("multiplicity");permutations++;
      if((pow(a,d-1n,d)*p)%d!==p%d||prod(ys)%d!==p%d)throw Error("product");products++;
      if(!equal(sorted.slice(1),xs))drop++;
      if(sorted.length>1){const mutant=sorted.slice();mutant[0]=mutant[1];if(!equal(mutant,xs))dup++;}
    }
  }
  return {membership,exponents,accepted,permutations,products,nonunit,drop,dup,prime,composite}
};
const expected = {"membership":4272,"exponents":294802,"accepted":4958,"permutations":4958,"products":4958,"nonunit":3230,"drop":4958,"dup":4956,"prime":1878,"composite":3080};
const actual = run();
if (JSON.stringify(actual) !== JSON.stringify(expected)) throw Error(JSON.stringify(actual));
console.log(JSON.stringify(actual));
