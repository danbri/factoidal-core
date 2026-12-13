// Test-only model, not the Lean executable. Small integers are exact.
function test(){
 const c={powers:0,accepted:0,residues:0,wrongExponent:0,zeroExponent:0,composite:0};
 const check=(v)=>{if(!v)throw Error("residue differential mismatch");};
 const pow=(a,k,d)=>{let t=1; for(let i=0;i<k;i++)t=(t*a)%d;return t;};
 const inverse=(a,d)=>{let t=0,u=1,r=d,s=a;while(s){const q=Math.floor(r/s);[t,u]=[u,t-q*u];[r,s]=[s,r-q*s];}return r===1?(t%d+d)%d:null;};
 for(let d=2;d<=40;d++){
  const composite=Array.from({length:d-2},(_,i)=>i+2).some(i=>d%i===0);
  for(let a=0;a<2*d;a++){
   const inv=inverse(a,d); if(inv===null)c.zeroExponent++;
   for(let k=1;k<=d;k++){
    c.powers++; if(pow(a,k,d)!==1)continue;
    c.accepted++; if(composite)c.composite++;
    const b=pow(a,k-1,d); check(b===inv);
    if(pow(a,k,d)!==inv)c.wrongExponent++;
    const f=new Set(),g=new Set();
    for(let x=1;x<d;x++){
     const y=a*x%d,z=b*x%d;
     check(y>0&&y<d&&z>0&&z<d&&b*y%d===x&&a*z%d===x);
     f.add(y);g.add(z);c.residues++;
    }
    check(f.size===d-1&&g.size===d-1);
   }
  }
 }
 check(JSON.stringify(c)===JSON.stringify({powers:44278,accepted:6184,residues:174182,wrongExponent:4546,zeroExponent:660,composite:4810}));
 return c;
}
console.log(JSON.stringify(test()));
