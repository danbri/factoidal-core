// Test-only bounded comparison. Never imported by a protocol executable.
import {readFileSync} from 'node:fs';
const source=readFileSync(new URL('../G1PublicKey.lean',import.meta.url),'utf8');
const p=0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaabn;
if(BigInt(source.match(/def modulus : Nat :=\s*(0x[0-9a-f]+)/)[1])!==p)throw Error('modulus pin');
function fixed(m,f,b,e,a){for(let j=0;j<f;j++){if(e%2n===1n)a=a*b%m;b=b*b%m;e/=2n;}return a;}
function early(m,f,b,e,a){while(f--&&e){if(e&1n)a=a*b%m;b=b*b%m;e>>=1n;}return a;}
function msb(m,b,e){let r=1n;for(const bit of e.toString(2)){r=r*r%m;if(bit==='1')r=r*b%m;}return r;}
let x=1n,cases=0,zero=0,trunc=0;
const next=()=>x=(1664525n*x+1013904223n)%2n**32n;
for(const m of [2n,3n,4n,5n,7n,11n,17n,31n,97n,p]){
 for(const f of [0,1,2,3,7,8,16,32,128,381]){
  for(let i=0;i<32;i++){
   next();const b=(x*x+x)%m;
   next();const e=i===0?0n:i===1&&f?1n<<BigInt(f-1):x%2n**BigInt(f);
   const a=next()%m;
   const r=fixed(m,f,b,e,a);
   if(r!==early(m,f,b,e,a)||r!==a*msb(m,b,e)%m)throw Error('loop mismatch');
   cases++;if(e===0n)zero++;if(f&&fixed(m,f-1,b,e,a)!==r)trunc++;
  }
 }
}
let recovery=0;
for(const b of [0n,1n,2n,3n,4n,p-1n,p,p+1n,2n*p-1n]){
 const e=(p+1n)/4n;
 if(fixed(p,381,b,e,1n)!==msb(p,b,e))throw Error('recovery mismatch');
 recovery++;
}
if(cases!==3200||zero!==660||trunc!==550||recovery!==9)throw Error('inventory mismatch');
console.log(JSON.stringify({cases,zero,truncatedFuelDiscrepancies:trunc,recovery}));
