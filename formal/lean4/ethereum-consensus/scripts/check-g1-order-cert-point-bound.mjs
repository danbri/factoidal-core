// Development only: arithmetic implication, not curve/group refinement.
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
const source = readFileSync(new URL('../G1PublicKey.lean',import.meta.url));
if(createHash('sha256').update(source).digest('hex')!=='e02d51ad55adbeff5f960e63253fc56384f0f44ffcaf611a53f8ea0d22c09255')throw Error('source hash');
const p=BigInt(source.toString().match(/def modulus : Nat :=\s*(0x[0-9a-f]+)/)[1]);
const r=BigInt(source.toString().match(/def order : Nat :=\s*(0x[0-9a-f]+)/)[1]);
function checkBounds(p,r){
  if(!(4n*p<(r-1n)**2n))throw Error("concrete inequality");
  let cases=0,accepted=0,composite=0,equalityControls=0;
  for(let n=2;n<=512;n++){
    const divisors=[];for(let d=2;d<=n;d++)if(n%d===0)divisors.push(d);
    const primes=divisors.filter(d=>!divisors.some(e=>e<d&&d%e===0));
    for(let k=2;k<=2*n+2;k++){
      cases++;
      const covered=primes.every(d=>k<=2*d+1);
      const difference=(k-1)**2-4*n;
      if(covered&&difference===0&&divisors.length>1)equalityControls++;
      if(covered&&difference>0){accepted++;if(divisors.length>1)composite++;}
    }
  }
  if(cases!==263165||accepted!==42412||composite!==0||equalityControls!==8)throw Error("bounded arithmetic control mismatch");
  return {cases,accepted,composite,equalityControls,concreteSize:true};
}
console.log(JSON.stringify(checkBounds(p,r)));
