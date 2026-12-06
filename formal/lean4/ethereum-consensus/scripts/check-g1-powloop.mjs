// Independent left-to-right binary oracle; test only, no runtime import.
const p=0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaabn;
function oracle(b,e,a){let q=1n;for(const bit of e.toString(2)){q=q*q%p;if(bit==="1")q=q*b%p;}return a*q%p;}
function loop(n,b,e,a,mut=false){for(let i=0;i<n;i++){if((e%2n===1n)!==mut)a=a*b%p;b=b*b%p;e/=2n;}return a;}
const bases=[0n,1n,2n,3n,17n,p-1n,p,p+1n,2n*p+5n];
const accs=[0n,1n,2n,p-1n];
let small=0,large=0,wrong=0,trunc=0,noncanonical=0;
for(let n=0;n<=7;n++)for(let e=0n;e<2n**BigInt(n);e++)for(const b of bases)for(const a of accs){const expected=oracle(b,e,a);if(loop(n,b,e,a)!==expected||expected!==a*b**e%p)throw Error("small");small++;if(loop(n,b,e,a,true)!==expected)wrong++;}
const exps=[0n,1n,2n,3n,(p+1n)/4n,p-2n,2n**380n,2n**381n-1n];
for(const e of exps)for(const b of bases)for(const a of accs){const expected=oracle(b,e,a);if(loop(381,b,e,a)!==expected)throw Error("large");large++;if(loop(381,b,e,a,true)!==expected)wrong++;if(loop(380,b,e,a)!==expected)trunc++;}
for(const a of [p,p+1n,2n*p])if(loop(0,2n,0n,a)!==oracle(2n,0n,a))noncanonical++;
if(small!==9180||large!==288||wrong===0||trunc===0||noncanonical!==3)throw Error("inventory");
console.log(JSON.stringify({small,large,wrong,trunc,noncanonical}));
