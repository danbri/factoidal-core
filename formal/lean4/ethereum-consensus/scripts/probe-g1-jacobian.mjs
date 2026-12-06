// Test-only native harness generation; independent affine oracle uses Node BigInt.
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {execFileSync} from 'node:child_process';
import {join} from 'node:path';
function build() {
const p=0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaabn;
const b=0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffen;
const mod=x=>(x%p+p)%p;
const pow=(a,n)=>{let t=1n;for(;n;n>>=1n,a=mod(a*a))if(n&1n)t=mod(t*a);return t};
const neg=q=>q&&[q[0],mod(-q[1])];
const phi=q=>q&&[mod(b*q[0]),q[1]];
const add=(a,c)=>{if(!a)return c;if(!c)return a;let [x,y]=a,[u,v]=c;if(x===u&&mod(y+v)===0n)return null;let l=x===u?mod(3n*x*x*pow(mod(2n*y),p-2n)):mod((v-y)*pow(mod(u-x),p-2n));let xx=mod(l*l-x-u);return [xx,mod(l*(x-xx)-y)]};
const eq=(a,c)=>a===null||c===null?a===c:a[0]===c[0]&&a[1]===c[1];
const G=[0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bbn,0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1n];
const points=[G,neg(G),[0n,2n],[0n,p-2n],add(G,G)];
for(let x=1n;points.length<20;x++){let rhs=mod(x*x*x+4n),y=pow(rhs,(p+1n)/4n);if(mod(y*y)===rhs)points.push([x,y]);}
const rows=[];let controls=0, generic=0, equal=0, opposite=0, identity=0, cyclo=0;
for(let i=0;i<points.length;i++){
 let a=points[i];
 if(!eq(add(add(a,phi(a)),phi(phi(a))),null))throw Error("cyclotomic");
 if(!eq(add(phi(a),phi(a)),phi(add(a,a))))throw Error("doubling");
 cyclo++;
 for(let c of [a,neg(a),points[(i+1)%points.length],points[(i+7)%points.length]]){
  let w=add(a,c);if(!eq(add(phi(a),phi(c)),phi(w)))throw Error("affine equivariance");
  if(w!==null&&!eq(w,[mod(w[0]+1n),w[1]]))controls++;
  for(let z of [1n,7n,p-1n]){
   if(eq(a,c))equal++;else if(eq(neg(a),c))opposite++;else generic++;
   rows.push({P:[mod(a[0]*z*z),mod(a[1]*z*z*z),z],Q:c,D:add(a,a),S:w,generic:a[0]!==c[0]});
  }
 }
 rows.push({P:[0n,1n,0n],Q:a,D:null,S:a,generic:false});identity++;
}
const ap=q=>`⟨${q[0]}, ${q[1]}⟩`;
const opt=q=>q?`some ${ap(q)}`:"none";
const row=x=>`  ⟨⟨${x.P.join(", ")}⟩, ${ap(x.Q)}, ${opt(x.D)}, ${opt(x.S)}, ${x.generic}⟩`;
return {lean:rows.map(row).join(",\n"), count:rows.length, controls,generic,equal,opposite,identity,cyclo};
}
const path="G1PublicKey.lean";
const pin=execFileSync("git",["hash-object",path],{encoding:"utf8"}).trim();
if(pin!=="c046f6d470909b6b65f90d3eebd16eb9fb435806")throw Error("source pin");
const out=process.argv[2];if(!out)throw Error("output directory required");
const data=build();if(data.count!==260||data.controls!==58||data.generic!==114||data.equal!==60||data.opposite!==66||data.identity!==20||data.cyclo!==20)throw Error("fixture inventory");
mkdirSync(out,{recursive:true});
const harness=readFileSync("scripts/g1-jacobian-probe.lean.txt","utf8").replace("FIXTURE_ROWS",data.lean);
writeFileSync(join(out,"G1PublicKey.lean"),readFileSync(path,"utf8")+"\n"+harness);
console.log(JSON.stringify({...data,lean:undefined}));
