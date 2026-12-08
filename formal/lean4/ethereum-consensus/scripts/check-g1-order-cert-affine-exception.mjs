const counts=[0,0,0,0];
const mod=(a,d)=>((a%d)+d)%d;
for(const d of [5,7,11,13,17,19,23,29,31]){
 for(let x=0;x<d;x++)for(let y=0;y<d;y++){
  if(mod(y*y-x*x*x-4,d)!==0)continue;
  for(let z=1;z<d;z++){
   const X=mod(x*z*z,d),Y=mod(y*z*z*z,d);
   for(let v=0;v<d;v++){
    const H=mod(x*z*z-X,d),T=mod(v*z*z*z-Y,d);
    if(H!==0)throw Error('H');
    if(mod(v*v-x*x*x-4,d)===0){
     if(T===0){if(v!==y)throw Error('equal');counts[0]++;}
     else{if(v===y||v+y!==d)throw Error('opposite');counts[1]++;}
    }else if(T!==0&&v+y!==d)counts[2]++;
   }
  }
 }
}
for(const d of [8,9,15,21,25,27])for(let x=0;x<d;x++)for(let y=0;y<d;y++)for(let v=0;v<d;v++){
 if(mod(y*y-x*x*x-4,d)===0&&mod(v*v-x*x*x-4,d)===0&&y!==v&&y+v!==d)counts[3]++;
}
if(counts.some(n=>n===0))throw Error('empty controls');
console.log(counts.join(','));
