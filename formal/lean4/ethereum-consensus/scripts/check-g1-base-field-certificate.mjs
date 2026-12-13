// Test-only certificate arithmetic for #1436. No protocol runtime use.
function certificateProbe() {
  const p=0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaabn;
  const r=0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n;
  const G=[0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bbn,0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1n];
  const factors=[[2n,32n],[3n,1n],[11n,1n],[19n,1n],[10177n,1n],[906349n,2n],[2508409n,1n],[125527n,1n],[859267n,1n],[2529403n,1n],[52437899n,1n],[254760293n,2n]];
  const mod=a=>(a%p+p)%p;
  const gcd=(a,b)=>{while(b!==0n){[a,b]=[b,a%b]}return a<0n?-a:a};
  const pow=(a,e,m)=>{let v=1n;while(e>0n){if(e&1n)v=v*a%m;a=a*a%m;e>>=1n}return v};
  const eq=(a,b)=>a===null||b===null?a===b:a[0]===b[0]&&a[1]===b[1];
  const on=P=>P===null||(P.length===2&&P.every(v=>v>=0n&&v<p)&&mod(P[1]**2n-P[0]**3n-4n)===0n);
  const check=(v,msg)=>{if(!v)throw Error(msg)};
  function smallPrime(q){if(q<2n)return false;for(let d=2n;d*d<=q;d++)if(q%d===0n)return false;return true}
  function verifyOrder(fs){
    check(fs.reduce((v,[q,e])=>v*q**e,1n)===r-1n,"factor product");
    check(fs.every(([q,e])=>e>0n&&smallPrime(q)),"prime factors");
    check(pow(7n,r-1n,r)===1n,"Lucas full power");
    check(fs.every(([q])=>gcd(pow(7n,(r-1n)/q,r)-1n,r)===1n),"Lucas proper powers");
  }
  function inverse(a){let t=0n,u=1n,b=p,c=mod(a);while(c!==0n){let k=b/c;[b,c]=[c,b-k*c];[t,u]=[u,t-k*u]}check(b===1n,"unit inverse");return mod(t)}
  // Trace producer. The checker below checks the slope by multiplication,
  // rather than trusting the inverse calculation or exponentiating modulo p.
  function produce(A,B){
    if(A===null)return {kind:"left",out:B};
    if(B===null)return {kind:"right",out:A};
    const [a,b]=A,[c,d]=B;
    if(a===c&&mod(b+d)===0n)return {kind:"opposite",out:null};
    const same=eq(A,B);
    check(same||a!==c,"producer exceptional pair");
    const den=same?2n*b:c-a,num=same?3n*a*a:d-b;
    const m=mod(num*inverse(den)),u=mod(m*m-a-c),v=mod(m*(a-u)-b);
    return {kind:same?"double":"chord",m,out:[u,v]};
  }
  const bits=r.toString(2);
  let A=null,trace=[];
  for(const bit of bits){let row=produce(A,A);trace.push(row);A=row.out;if(bit==="1"){row=produce(A,G);trace.push(row);A=row.out}}
  function verifyTrace(rows,gen=G){
    check(gen!==null&&on(gen),"finite generator");
    let acc=null,i=0,units=0,exceptions=0;
    function step(B){
      check(i<rows.length,"truncated trace");
      const row=rows[i++],A=acc,C=row.out;
      check(on(A)&&on(B)&&on(C),"canonical curve coordinates");
      if(A===null){check(row.kind==="left"&&eq(C,B),"left identity");exceptions++}
      else if(B===null){check(row.kind==="right"&&eq(C,A),"right identity");exceptions++}
      else {
        const [a,b]=A,[c,d]=B;
        if(a===c&&mod(b+d)===0n){check(row.kind==="opposite"&&C===null,"opposite identity");exceptions++}
        else {
          const same=eq(A,B);
          check(same||a!==c,"exceptional pair");
          const den=same?2n*b:c-a,num=same?3n*a*a:d-b;
          check(row.kind===(same?"double":"chord")&&C!==null,"finite operation");
          check(gcd(den,p)===1n,"denominator unit");
          const m=row.m;
          check(typeof m==="bigint"&&m>=0n&&m<p&&mod(m*den-num)===0n,"slope equation");
          check(mod(C[0]-(m*m-a-c))===0n&&mod(C[1]-(m*(a-C[0])-b))===0n,"output equation");
          units++;
        }
      }
      acc=C;
    }
    for(const bit of bits){step(acc);if(bit==="1")step(gen)}
    check(i===rows.length,"extra trace rows");
    check(acc===null,"order trace must end at identity");
    return {rows:i,units,exceptions};
  }
  verifyOrder(factors);
  check(gcd(p,6n)===1n,"nonsingularity at all prime divisors");
  check((r-1n)**2n>4n*p,"2 sqrt(p)+1 < r");
  check(r*r>2n*p+1n,"r^2 > elementary point count bound");
  const result=verifyTrace(trace);
  const k=trace.findIndex(t=>t.m!==undefined);
  const mutate=(i,v)=>trace.map((t,j)=>j===i?{...t,...v}:t);
  const controls=[
    ["wrong slope",()=>verifyTrace(mutate(k,{m:mod(trace[k].m+1n)}))],
    ["wrong coordinate",()=>verifyTrace(mutate(k,{out:[mod(trace[k].out[0]+1n),trace[k].out[1]]}))],
    ["wrong branch",()=>verifyTrace(mutate(k,{kind:"opposite"}))],
    ["truncated",()=>verifyTrace(trace.slice(0,-1))],
    ["extra row",()=>verifyTrace([...trace,trace[0]])],
    ["wrong final point",()=>verifyTrace(mutate(trace.length-1,{out:G}))],
    ["infinite generator",()=>verifyTrace(trace,null)],
    ["incorrect factor",()=>verifyOrder(factors.map(([q,e],i)=>[i===0?4n:q,e]))]
  ];
  const rejected=[];
  for(const [label,run] of controls){let err;try{run()}catch(e){err=e.message}check(err!==undefined,"mutation accepted: "+label);rejected.push([label,err])}
  return {pBits:p.toString(2).length,rBits:bits.length,...result,controls:rejected,pointCountBound:"2q+1",status:"certificate arithmetic passed; mathematical refinement not kernel checked"};
}
console.log(JSON.stringify(certificateProbe(), null, 2));
