// Development-only arithmetic model, not a runtime implementation.
import assert from 'node:assert/strict';
const mod=(a,m)=>((a%m)+m)%m;
const gcd=(a,b)=>{while(b!==0){[a,b]=[b,a%b]}return a};
const counts={guarded:0,chord:0,equal:0,opposite:0,curve:0,omittedH:0,omittedT:0,omittedOpposite:0};
for(let m=2;m<=12;m++)for(let d=2;d<=m;d++)if(m%d===0)
 for(let z=1;z<m;z++)for(let x=0;x<m;x++)for(let y=0;y<m;y++)
 for(let qx=0;qx<m;qx++)for(let qy=0;qy<m;qy++){
  const u=mod(qx*mod(z*z,m),m),s=mod(qy*mod(mod(z*z,m)*z,m),m);
  const h=mod(u+m-x%m,m),t=mod(s+m-y%m,m);
  const hUnit=gcd(h,m)===1,tUnit=gcd(t,m)===1,opp=mod(s+y,m)===0;
  const doubleOK=y===0||gcd(y,m)===1;
  const guard=h!==0?hUnit:t===0?doubleOK:tUnit&&opp;
  const hr=mod(mod(qx,d)*mod(z*z,d)-mod(x,d),d);
  const tr=mod(mod(qy,d)*mod(z*z*z,d)-mod(y,d),d);
  const sr=mod(qy*z*z*z,d);
  assert.equal(h%d,hr);assert.equal(t%d,tr);
  if(guard){
   counts.guarded++;
   assert.equal(h===0,hr===0);
   if(h!==0)counts.chord++;
   else{assert.equal(t===0,tr===0);if(t===0)counts.equal++;else{counts.opposite++;assert.equal(mod(sr+y%d,d),0)}}
   if(gcd(z,m)===1&&mod(y*y-x*x*x-4*z**6,m)===0&&mod(qy*qy-qx*qx*qx-4,m)===0)counts.curve++;
  }
  if(h!==0&&!hUnit&&hr===0)counts.omittedH++;
  if(h===0&&t!==0&&!tUnit&&opp&&tr===0)counts.omittedT++;
  if(h===0&&t!==0&&tUnit&&!opp&&mod(sr+y%d,d)!==0)counts.omittedOpposite++;
 }
for(const k of ['chord','equal','opposite','curve','omittedH','omittedT','omittedOpposite'])assert.ok(counts[k]>0,k);
console.log(JSON.stringify(counts));
