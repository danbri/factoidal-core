// Development-only bounded injection experiment, not protocol runtime.
function experiment(){
  const s={functions:0,valid:0,duplicate:0,outOfRange:0,compressed:0,strictControls:0,curveFamilies:0,curvePoints:0};
  const assert=b=>{if(!b)throw Error("bounded injection test")};
  for(let n=0;n<=4;n++)for(let m=0;m<=5;m++){
    for(let k=0;k<(n+1)**m;k++){
      let q=k;const xs=[];for(let i=0;i<m;i++){xs.push(q%(n+1));q=Math.floor(q/(n+1));}
      s.functions++;
      if(xs.some(x=>x>=n)){s.outOfRange++;continue;}
      if(new Set(xs).size!==m){s.duplicate++;continue;}
      s.valid++;assert(m<=n);
      if(m){const a=xs[m-1],ys=xs.slice(0,-1).map(x=>x<a?x:x-1);
        assert(new Set(ys).size===m-1&&ys.every(y=>0<=y&&y<n-1));
        s.compressed+=ys.length;
        const bad=xs.slice(0,-1).map(x=>x<a?x-1:x);
        if(bad.some(y=>y<0||y>=n-1)||new Set(bad).size!==bad.length)s.strictControls++;
      }
    }
  }
  for(let d=2;d<100;d++){
    let prime=true;for(let i=2;i*i<=d;i++)if(d%i===0)prime=false;
    if(!prime)continue;
    let count=1;const codes=new Set([2*d]);
    for(let x=0;x<d;x++)for(let y=0;y<d;y++)if((y*y-x*x*x-4)%d===0){
      count++;codes.add(2*x+(2*y<d?0:1));
    }
    assert(count===codes.size&&count<=2*d+1);
    s.curveFamilies++;s.curvePoints+=count;
  }
  assert(JSON.stringify(s)===JSON.stringify({functions:5704,valid:89,duplicate:1710,outOfRange:3905,compressed:152,strictControls:62,curveFamilies:25,curvePoints:1078}));
  return s;
}
console.log(JSON.stringify(experiment()));
