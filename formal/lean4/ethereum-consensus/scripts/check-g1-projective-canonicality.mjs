// Test-only coordinate representation model. Includes non-curve triples;
// these checks do not test or assert the mathematical group law.
function run(){
  const p=0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaabn;
  const r=0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n;
  const mod=x=>(x%p+p)%p;
  const canonical=v=>v.every(x=>x>=0n&&x<p);
  const O=[0n,1n,0n];
  function dbl([X,Y,Z],mut=false){
    if(!Z||!Y)return O;
    let a=mod(X*X),b=mod(Y*Y),c=mod(b*b),d=mod(4n*X*b),e=mod(3n*a);
    let x=mod(e*e-2n*d),y=mod(e*(d-x)-8n*c);
    return [x,y,mut?2n*mod(Y*Z):mod(2n*Y*Z)];
  }
  function mixed([X,Y,Z],[x,y],mut=false){
    if(!Z)return [x,y,1n];
    const zz=mod(Z*Z),h=mod(x*zz-X),s=mod(y*zz*Z-Y);
    if(!h)return !s?dbl([X,Y,Z],mut):O;
    const hh=mod(h*h),hhh=mod(h*hh),v=mod(X*hh);
    const xx=mod(s*s-hhh-2n*v),yy=mod(s*(v-xx)-Y*hhh);
    return [xx,yy,mut?Z*h:mod(Z*h)];
  }
  const a=[0n,1n,2n,p-1n,p,p+1n], b=a.slice(0,4);
  let doubles=0, adds=0, loops=0, doubleMut=0, addMut=0;
  for(const X of a)for(const Y of a)for(const Z of a){
    const P=[X,Y,Z];
    if(!canonical(dbl(P)))throw Error('double bound');
    doubles++; if(!canonical(dbl(P,true)))doubleMut++;
    for(const x of b)for(const y of b){
      if(!canonical(mixed(P,[x,y])))throw Error('mixed bound');
      adds++; if(!canonical(mixed(P,[x,y],true)))addMut++;
    }
  }
  for(const x of b)for(const y of b){
    let P=O;
    for(let j=254;j>=0;j--){
      P=dbl(P);
      if((r>>BigInt(j))&1n)P=mixed(P,[x,y]);
      if(!canonical(P))throw Error('order loop bound');
      loops++;
    }
    if((P[2]===0n)!==(mod(P[2])===0n))throw Error('zero equivalence');
  }
  if(doubles!==216||adds!==3456||loops!==4080||!doubleMut||!addMut)throw Error('inventory/mutation');
  return {doubles,adds,loopSteps:loops,doubleMut,addMut};
}
console.log(JSON.stringify(run()));
