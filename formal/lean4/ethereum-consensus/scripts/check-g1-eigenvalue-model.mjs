// Finite cyclic-group model test only. No runtime implementation.
let count=0,accepted=0,nonzero=0,roots=0,mutant=0;
for(let n=2;n<=80;n++)for(let l=0;l<n;l++){
  if((l*l+l+1)%n!==0)continue;
  roots++;
  for(let k=-10;k<=10;k++)for(let q=0;q<n;q++){
    count++;
    if(((l-k)*q)%n!==0)continue;
    accepted++;
    if(q)nonzero++;
    if(((k*k+k+1)*q)%n!==0)throw Error("model disagreement");
    if(((k*k+k)*q)%n!==0)mutant++;
  }
}
if(count!==25095||accepted!==1403||nonzero!==794||roots!==29||mutant!==794)
  throw Error("model inventory or mutation control");
console.log(JSON.stringify({count,accepted,nonzero,roots,mutant}));

 // Independent modular coordinate model; not a client implementation.
const p=0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaabn;
const beta=0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffen;
const pow=(x,n)=>{let a=1n;for(;n;n>>=1n,x=x*x%p)if(n&1n)a=a*x%p;return a};
const coords=(x,y,s)=>x<p&&y<p&&y*y%p===(x*x*x+4n)%p&&(y>(p-1n)/2n)===s;
let tested=0,valid=0,mutated=0;
for(const x of [...Array.from({length:256},(_,i)=>BigInt(i)),p-1n,0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bbn]){
  const y=pow((x*x*x+4n)%p,(p+1n)/4n);
  for(const v of [y,(p-y)%p,0n,1n,p-1n,p])for(const sign of [false,true]){
    const want=coords(x,v,sign);
    if(coords(beta*x%p,v,sign)!==want)throw Error("coordinate disagreement");
    if(coords(0n,v,sign)!==want)mutated++;
    tested++;if(want)valid++;
  }
}
if(tested!==3096||valid!==248||mutated!==246)throw Error("coordinate inventory or mutation");
console.log(JSON.stringify({coordinateRows:tested,valid,mutated}));
