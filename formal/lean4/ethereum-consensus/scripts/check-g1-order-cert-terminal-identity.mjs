// Development-only terminal representation controls; no runtime dependency.
function terminalControls(){
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 let checked=0, valid=0, mutants=0, collapse=0;
 for(let m=2;m<=64;m++)for(let d=2;d<=m;d++){
   if(m%d)continue;
   for(let x=0;x<m;x++)for(let y=0;y<m;y++){
     checked++;
     const a=[x,y,0], guard=x===0&&y===1;
     if(guard){
       valid++;
       if(a.map(v=>v%d).join(',')!=='0,1,0')throw Error('identity reduction');
     }else mutants++;
   }
   for(let z=1;z<m;z++)if(z%d===0){
     collapse++;
     if(gcd(z,m)===1)throw Error('unit collapse');
   }
 }
 const counts=[checked,valid,mutants,collapse];
 if(counts.join(',')!=='361076,216,360860,1107')throw Error('inventory '+counts);
 return counts;
}
console.log('terminal candidates/canonical/noncanonical controls/nonunit collapse:',terminalControls().join(' '));
