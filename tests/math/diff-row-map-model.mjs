// Test-only abstract row model; not a Lean build or runtime oracle.
console.log(JSON.stringify((function run(){
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const words=(alphabet,max)=>{let out=[[]],layer=[[]];for(let i=0;i<max;i++){layer=layer.flatMap(x=>alphabet.map(y=>[...x,y]));out.push(...layer)}return out};
 const pool=words(["x","y","opaque"],2),rows=words(pool,3),prefixes=words(pool,1);
 const fs=[x=>x==="x"?"1":x==="y"?"0":"unsupported",x=>["tag",x],()=>0];
 const old=(acc,rs,f)=>rs.length===0?[...acc].reverse():old([rs[0].map(f),...acc],rs.slice(1),f);
 const matrix=(rs,f)=>rs.map(row=>row.map(f));
 const fast=(acc,rs,f)=>[...acc].reverse().concat(matrix(rs,f));
 const mutants=[(a,r,f)=>[...a].reverse().concat(matrix([...r].reverse(),f)),(a,r,f)=>[...a].reverse().concat(matrix(r.map(x=>[...x].reverse()),f)),(a,r,f)=>[...a].reverse().concat(matrix(r.filter(x=>x.length),f)),(a,r,f)=>[...a].reverse().concat(matrix(r.filter((x,i)=>r.findIndex(y=>equal(x,y))===i),f)),(a,r,f)=>matrix(r,f),(a,r,f)=>[...a].reverse().concat(matrix(r.slice(1),f))];
 let comparisons=0,matrixComparisons=0;const detected=mutants.map(()=>0);
 for(const f of fs)for(const rs of rows){if(!equal(old([],rs,f),matrix(rs,f)))throw Error("matrix discrepancy");matrixComparisons++;for(const acc of prefixes){const expected=old(acc,rs,f);if(!equal(expected,fast(acc,rs,f)))throw Error("prefix discrepancy");comparisons++;for(let i=0;i<mutants.length;i++)if(!equal(expected,mutants[i](acc,rs,f)))detected[i]++}}
 if(detected.some(n=>n===0))throw Error("undetected mutation");
 const wide=Array.from({length:20000},(_,i)=>i%3===0?[]:[String(i)]);const res=matrix(wide,x=>["tag",x]);if(res.length!==wide.length||res.some((x,i)=>!equal(x,wide[i].map(y=>["tag",y]))))throw Error("wide case");
 return {comparisons,matrixComparisons,detected,wide:wide.length};
})()));
