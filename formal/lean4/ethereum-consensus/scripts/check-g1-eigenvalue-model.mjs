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
