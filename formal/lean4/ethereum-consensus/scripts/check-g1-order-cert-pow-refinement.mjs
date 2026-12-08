// Development-only independent left-to-right and direct-power comparators.
function checks(){
 const modpow=(m,b,e)=>{let a=1n%m;for(const bit of e.toString(2)){a=a*a%m;if(bit==="1")a=a*b%m}return a;};
 const loop=(m,f,b,e,a,mut=0)=>{for(let i=0;i<f;i++){if(e===0n||(mut===2&&e===1n))return a;if((e%2n===1n)!==(mut===1))a=a*b%m;b=b*b%m;e/=2n;}return a;};
 let small=0,wide=0,skip=0,early=0,fuel=0,accControl=0;
 for(const m of [1n,2n,3n,4n,6n,7n,11n,16n,97n])for(let f=0;f<=6;f++)for(let e=0n;e<2n**BigInt(f);e++)for(const b of [0n,1n,2n,m-1n,m,m+1n,2n*m+5n])for(const a of [...new Set([0n,1n%m,(m-1n)])]){
 const expected=a*b**e%m;if(loop(m,f,b,e,a)!==expected||a*modpow(m,b,e)%m!==expected)throw Error("small");
 small++;if(loop(m,f,b,e,a,1)!==expected)skip++;if(loop(m,f,b,e,a,2)!==expected)early++;}
 const r=0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n;
 for(const m of [r,r-1n,2n**255n-1n])for(const b of [0n,1n,2n,5n,m-1n,m,m+1n])for(const a of [0n,1n,m-1n])for(const e of [0n,1n,2n,3n,m-1n,(m-1n)/2n,2n**254n,2n**255n-1n]){
 const expected=a*modpow(m,b,e)%m;if(loop(m,255,b,e,a)!==expected)throw Error("wide");wide++;
 if(loop(m,254,b,e,a)!==expected)fuel++;if(loop(m,255,b,e,a,1)!==expected)skip++;if(loop(m,255,b,e,a,2)!==expected)early++;}
 for(const m of [1n,7n,r])if(loop(m,255,2n,0n,m)!==0n)accControl++;
 if(!skip||!early||!fuel||accControl!==3)throw Error("controls");
 return {small,wide,skip,early,fuel,accControl};
}
console.log(JSON.stringify(checks()));
