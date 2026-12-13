// Independent test-only certificate assembly model; not runtime code.
const nodes=[["449",[[2,6,3]]],["1607",[[73,1,2]]],["906349",[[1607,1,2]]],["609743",[[449,1,2],[97,1,2]]],["52437899",[[609743,1,2]]],["179",[[89,1,2]]],["359",[[179,1,2]]],["110573",[[359,1,2]]],["2653753",[[110573,1,2]]],["63690073",[[2653753,1,2]]],["254760293",[[63690073,1,2]]],["order",[[2,32,5],[906349,2,2],[52437899,1,2],[254760293,2,2]]]];
const r=0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
const pow=(a,k,n)=>{let v=1n;while(k){if(k&1n)v=v*a%n;a=a*a%n;k>>=1n;}return v};
const witness=(n,q,a)=>pow(a,n-1n,n)===1n&&gcd(pow(a,(n-1n)/q,n)+n-1n,n)===1n;
const assert=(b)=>{if(!b)throw Error('certificate assembly model mismatch')};
const prime=n=>{if(n<2n)return false;for(let i=2n;i*i<=n;i++)if(n%i===0n)return false;return true};
let concrete=0,witnesses=0,products=0,subsets=0,accepted=0,missingWitness=0,overlap=0;
const certified=new Set([2n,73n,97n,89n]);for(const q of certified)assert(prime(q));
for(const [s,fs] of nodes){const n=s==='order'?r:BigInt(s);let F=1n;
 for(const [qi,ei,ai] of fs){const q=BigInt(qi),e=BigInt(ei),a=BigInt(ai),v=q**e;
 assert(certified.has(q)&&witness(n,q,a)&&(n-1n)%v===0n);witnesses++;
 assert(gcd(F,v)===1n);if(F!==1n)products++;F*=v;}
 assert(F*F>n&&(n-1n)%F===0n);certified.add(n);concrete++;
}
for(let n=2n;n<=200n;n++){
 let v=n-1n,fs=[];for(let q=2n;q<=v;q++){let f=1n;while(v%q===0n){v/=q;f*=q}if(f>1n)fs.push([q,f]);}
 const ds=[];for(let d=2n;d<=n;d++)if(n%d===0n&&prime(d))ds.push(d);
 const ws=fs.map(([q])=>{for(let a=1n;a<n;a++)if(a**(n-1n)%n===1n&&gcd(a**((n-1n)/q)%n+n-1n,n)===1n)return a;return 0n});
 for(let mask=1;mask<(1<<fs.length);mask++){let F=1n,ok=true;subsets++;
  for(let i=0;i<fs.length;i++)if(mask&(1<<i)){F*=fs[i][1];if(!ws[i])ok=false;}
  if(ok){assert(ds.every(d=>(d-1n)%F===0n));if(F*F>n){accepted++;assert(prime(n));}}
  if(!ok&&F*F>n&&!prime(n))missingWitness++;
 }
 for(const d of ds)for(let f=2n;f<d;f++)if((d-1n)%f===0n&&(d-1n)%(f*f)!==0n)overlap++;
}
assert(missingWitness>0&&overlap>0&&concrete===12&&witnesses===16);
console.log(JSON.stringify({concrete,witnesses,products,subsets,accepted,missingWitness,overlap}));
