// Test-only direct-power and divisor oracle. No protocol runtime code.
const gcd=(a,b)=>{while(b!==0n)[a,b]=[b,a%b];return a;};
const pow=(a,e,n)=>{let r=1n;while(e){if(e&1n)r=r*a%n;a=a*a%n;e>>=1n;}return r;};
function witness(n,q,a,mode=0){
 const t=pow(a,(n-1n)/q,n);
 return (mode===2||pow(a,n-1n,n)===1n)&&(mode===1||gcd(t+n-1n,n)===1n);
}
let cases=0,accepted=0,divisors=0,omitGcd=0,omitFermat=0,composite=0;
for(let n=2n;n<=96n;n++)for(let q=2n;q<=n;q++)if((n-1n)%q===0n)for(let a=0n;a<n;a++){
 cases++;
 const expected=a**(n-1n)%n===1n&&gcd(a**((n-1n)/q)%n+n-1n,n)===1n;
 const ok=witness(n,q,a);
 if(ok!==expected)throw Error("witness mismatch");
 if(ok)accepted++;
 const noGcd=witness(n,q,a,1),noFermat=witness(n,q,a,2);
 for(let d=2n;d<=n;d++)if(n%d===0n){
  const prop=a**(n-1n)%d===1n&&a**((n-1n)/q)%d!==1n;
  if(ok){divisors++;if(d<n)composite++;if(!prop)throw Error("divisor implication");}
  if(noGcd&&!prop)omitGcd++;
  if(noFermat&&!prop)omitFermat++;
 }
}
let bounds=0,admitted=0,square=0;
for(let n=2;n<=1024;n++){
 const ds=Array.from({length:n-1},(_,i)=>i+2).filter(d=>n%d===0);
 const prime=ds.length===1;
 for(let F=1;F<=Math.ceil(Math.sqrt(n))+1;F++){
  bounds++;
  const lower=ds.every(d=>d>=F);
  if(F*F>n&&lower){admitted++;if(!prime)throw Error("factor bound");}
  if(F*F>=n&&lower&&!prime)square++;
 }
}
if(!omitGcd||!omitFermat||!square||!composite)throw Error("controls");
console.log(JSON.stringify({cases,accepted,divisors,composite,omitGcd,omitFermat,bounds,admitted,square}));
