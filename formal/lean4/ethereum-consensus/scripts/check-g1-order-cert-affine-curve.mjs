import assert from 'node:assert/strict';
const counts=Array(6).fill(0);
for(let d=2;d<25;d++){
  const m=(a,b)=>(a*b)%d;
  for(let z=0;z<d;z++){
    let i=0;
    for(let j=1;j<d;j++) if(m(j,z)===1){i=j;break;}
    const zz=m(z,z), z6=m(zz,m(zz,zz));
    for(let x=0;x<d;x++) for(let y=0;y<d;y++){
      const h=m(y,y)===(m(m(x,x),x)+m(4,z6))%d;
      const u=m(i,m(i,x)),v2=m(i,m(i,y)),v=m(i,v2);
      const rhs=(m(m(u,u),u)+4)%d, a=m(v,v)===rhs;
      if(i!==0){
        assert.equal(h,a);counts[0]++;counts[1]+=Number(h);
        counts[2]+=Number(!h);counts[3]+=Number(h&&m(v2,v2)!==rhs);
      }else if(h){counts[4]++;counts[5]+=Number(!a);}
    }
  }
}
assert(counts.every(n=>n>0));
console.log(JSON.stringify(counts));
