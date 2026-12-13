// Development-only bounded trace model; not native Lean or group-law evidence.
function runTest(){
 const counts=[0,0,0,0], eq=(a,b)=>a.every((x,i)=>x===b[i]), gcd=(a,b)=>b?gcd(b,a%b):a;
 for(const m of [5,7,11,13,25,35,49,55,65,77,121]) for(let d=2;d<=m;d++){
 if(m%d)continue;
 const ring=k=>{const mul=(a,b)=>a*b%k, sub=(a,b)=>(a+k-b)%k, sq=a=>mul(a,a);
 const dbl=([x,y,z])=>{if(!z||!y)return [[0,1,0],true];const a=sq(x),b=sq(y),c=sq(b),v=mul(4%k,mul(x,b)),e=mul(3%k,a),X=sub(sq(e),mul(2%k,v));return [[X,sub(mul(e,sub(v,X)),mul(8%k,c)),mul(2%k,mul(y,z))],gcd(y,k)===1];};
 const mix=(p,q)=>{const [x,y,z]=p;if(!z)return [[...q,1],true];const zz=sq(z),u=mul(q[0],zz),s=mul(q[1],mul(zz,z)),h=sub(u,x),t=sub(s,y);if(!h){if(!t)return dbl(p);return [[0,1,0],gcd(t,k)===1&&(s+y)%k===0];}const hh=sq(h),hhh=mul(h,hh),v=mul(x,hh),X=sub(sub(sq(t),hhh),mul(2%k,v));return [[X,sub(mul(t,sub(v,X)),mul(y,hhh)),mul(z,h)],gcd(h,k)===1];};
 return {dbl,mix};};
 const full=ring(m),red=ring(d),reduce=a=>a.map(v=>v%d),ok=([x,y,z])=>!z?x===0&&y===1:gcd(z,m)===1&&((y*y-x*x*x-4*((z*z%m)**3%m))%m+m)%m===0;
 const run=(n,q)=>{let a=[0,1,0],b=[0,1,0],guard=true;for(let i=3;i>=0;i--){guard=guard&&ok(a);let g;[a,g]=full.dbl(a);guard=guard&&g&&ok(a);[b]=red.dbl(b);if(n>>i&1){[a,g]=full.mix(a,q);guard=guard&&g&&ok(a);[b]=red.mix(b,reduce(q));}if(guard&&!eq(reduce(a),b))throw Error("prefix mismatch");}return [guard,a,b];};
 for(let x=0;x<m;x++)for(let y=0;y<m;y++){if((y*y-x*x*x-4)%m!==0)continue;for(let n=0;n<16;n++){const [guard,a,b]=run(n,[x,y]);counts[0]++;if(guard){counts[1]++;if(a[2]===0){counts[2]++;if(b[2]!==0)throw Error("terminal mismatch");}if(!eq(b,run(n^1,[x,y])[2]))counts[3]++;}}}
 }
 if(counts.join(",")!=="14704,7360,1412,7360")throw Error("inventory mismatch "+counts);
 return counts;
}
console.log('G1 trace reduction cases/guarded/terminal/bit-flip controls:', runTest().join(' '));
