// Development-only finite-curve enumeration, independent Python pow/Counter comparator.
function experiment() {
 const assert = (x)=>{if(!x) throw Error("point code control failed")};
 const s={moduli:0,points:0,primeModuli:0,primePoints:0,compositeCollisions:0,signOmittedCollisions:0,identityCollision:0};
 for(let d=2;d<100;d++){
  let prime=true;for(let k=2;k*k<=d;k++)if(d%k===0)prime=false;
  const codes=new Set(), xs=new Set();let n=0;
  for(let x=0;x<d;x++)for(let y=0;y<d;y++){
    if((y*y-x*x*x-4)%d!==0)continue;
    n++;const code=2*x+(2*y<d?0:1);
    assert(code>=0&&code<2*d);
    codes.add(code);xs.add(x);
  }
  assert(!codes.has(2*d));codes.add(2*d);
  assert(codes.size<=2*d+1);
  if(prime){assert(codes.size===n+1);s.primeModuli++;s.primePoints+=n;s.signOmittedCollisions+=n-xs.size;s.identityCollision+=Number(codes.has(0));}
  else s.compositeCollisions+=n+1-codes.size;
  s.moduli++;s.points+=n;
 }
 const expected={moduli:98,points:5143,primeModuli:25,primePoints:1053,compositeCollisions:1576,signOmittedCollisions:516,identityCollision:25};
 assert(JSON.stringify(s)===JSON.stringify(expected));
 return s;
}
console.log(JSON.stringify(experiment()));
