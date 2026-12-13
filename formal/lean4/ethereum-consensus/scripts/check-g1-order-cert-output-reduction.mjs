// Development-only exhaustive divisor-ring comparison. Number arithmetic is exact for m <= 12 and these bounded polynomial expressions.
function check(){
 const assert=(x,msg)=>{if(!x)throw Error(msg)};
 const mod=(a,m)=>((a%m)+m)%m, gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const eq=(a,b)=>a.every((v,i)=>v===b[i]);
 const C={sub:0,truncatedSub:0,double:0,mixed:0,lift:0,equal:0,chord:0,opposite:0,unguardedMixed:0,unguardedDouble:0};
 function concreteDouble([x,y,z],m){
  if(!z||!y)return [0,1,0];
  const mul=(a,b)=>a*b%m, sub=(a,b)=>(a+m-b%m)%m;
  const a=mul(x,x),b=mul(y,y),c=mul(b,b),v=mul(4,mul(x,b)),e=mul(3,a);
  const X=sub(mul(e,e),mul(2,v)),Y=sub(mul(e,sub(v,X)),mul(8,c));
  return [X,Y,mul(2,mul(y,z))];
 }
 function concreteMixed([x,y,z],[u,s],m){
  if(!z)return [u,s,1];
  const mul=(a,b)=>a*b%m, sub=(a,b)=>(a+m-b%m)%m;
  const zz=mul(z,z),h=sub(mul(u,zz),x),t=sub(mul(s,mul(zz,z)),y);
  if(!h)return !t?concreteDouble([x,y,z],m):[0,1,0];
  const hh=mul(h,h),hhh=mul(h,hh),v=mul(x,hh),X=sub(sub(mul(t,t),hhh),mul(2,v));
  return [X,sub(mul(t,sub(v,X)),mul(y,hhh)),mul(z,h)];
 }
 function modelDouble(p,d){
  const [x,y,z]=p.map(v=>v%d);
  if(!z||!y)return [0,1,0];
  const b=y*y,e=3*x*x,v=4*x*b,X=e*e-2*v;
  return [X,e*(v-X)-8*b*b,2*y*z].map(v=>mod(v,d));
 }
 function modelMixed(p,q,d){
  const [x,y,z]=p.map(v=>v%d),[u,s]=q.map(v=>v%d);
  if(!z)return [u,s,1];
  const h=u*z*z-x,t=s*z*z*z-y;
  if(!mod(h,d))return !mod(t,d)?modelDouble(p,d):[0,1,0];
  const v=x*h*h,X=t*t-h**3-2*v;
  return [X,t*(v-X)-y*h**3,z*h].map(v=>mod(v,d));
 }
 for(let m=2;m<=12;m++)for(let d=2;d<=m;d++){
  if(m%d)continue;
  for(let a=0;a<2*m;a++)for(let b=0;b<2*m;b++){
   const got=(a+m-b%m)%m%d,want=mod(a-b,d);
   assert(got===want,'subtraction');C.sub++;
   if(Math.max(a%d-b%d,0)!==want)C.truncatedSub++;
  }
  const pts=[[0,1,0]];
  for(let x=0;x<m;x++)for(let y=0;y<m;y++)for(let z=1;z<m;z++)
   if(!mod(y*y-x**3-4*z**6,m))pts.push([x,y,z]);
  for(const p of pts){
   const [x,y,z]=p,point=!z||gcd(z,m)===1,dg=!z||!y||gcd(y,m)===1;
   const a=concreteDouble(p,m).map(v=>v%d),b=modelDouble(p,d);
   if(point&&dg){assert(eq(a,b),'double');C.double++}
   else if(!eq(a,b))C.unguardedDouble++;
   for(let u=0;u<m;u++)for(let s=0;s<m;s++){
    const h=mod(u*z*z-x,m),t=mod(s*z*z*z-y,m);
    const mg=!z||(h?gcd(h,m)===1:!t?dg:gcd(t,m)===1&&!mod(s*z*z*z+y,m));
    const a=concreteMixed(p,[u,s],m).map(v=>v%d),b=modelMixed(p,[u,s],d);
    if(point&&mg){assert(eq(a,b),'mixed');C.mixed++;C[!z?'lift':h?'chord':!t?'equal':'opposite']++}
    else if(!eq(a,b))C.unguardedMixed++;
   }
  }
 }
 const expected={sub:6888,truncatedSub:2564,double:507,mixed:46654,lift:1722,equal:484,chord:44244,opposite:204,unguardedMixed:64596,unguardedDouble:526};
 for(const k of Object.keys(expected))assert(C[k]===expected[k],k);
 return C;
}
console.log(JSON.stringify(check()));
