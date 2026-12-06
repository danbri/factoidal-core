// Test-only arithmetic: independent extended Euclidean inverse, no runtime import.
const p=0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaabn;
const mod=x=>((x%p)+p)%p;
function inverse(z){let a=p,b=mod(z),s=0n,t=1n;while(b){const q=a/b;[a,b]=[b,a-q*b];[s,t]=[t,s-q*t];}return a===1n?mod(s):null;}
function power(b,e){let a=1n;for(let i=0;i<381;i++){if(e%2n)a=mod(a*b);b=mod(b*b);e/=2n;}return a;}
function normalise(X,Y,Z,exp=p-2n,ypower=3n){const i=power(Z,exp);return [mod(X*i*i),mod(Y*i**ypower)];}
const zs=[1n,2n,3n,p-1n,p-2n,p+1n,2n*p+19n];let state=1436n;for(let i=0;i<80;i++){state=mod(state*6364136223846793005n+1442695040888963407n);if(state)zs.push(state);}
let rows=0,wrongExp=0,wrongY=0,excluded=0;
for(const z of zs){const inv=inverse(z);if(inv===null||mod(z*inv)!==1n)throw Error("inverse");for(const x of [0n,1n,2n,p-1n,mod(z*z+17n)])for(const y of [0n,1n,p-1n,mod(z+7n)]){const X=mod(x*z*z),Y=mod(y*z*z*z);const actual=normalise(X,Y,z);const expected=[mod(X*inv*inv),mod(Y*inv*inv*inv)];if(actual[0]!==expected[0]||actual[1]!==expected[1]||actual[0]!==x||actual[1]!==y)throw Error("affine");if(mod(actual[0]*z*z)!==X||mod(actual[1]*z*z*z)!==Y)throw Error("cross");const bad=normalise(X,Y,z,p-3n);if(bad[0]!==x||bad[1]!==y)wrongExp++;if(normalise(X,Y,z,p-2n,2n)[1]!==y)wrongY++;rows++;}}
for(const z of [0n,p,2n*p]){if(inverse(z)!==null||power(z,p-1n)===1n)throw Error("excluded");excluded++;}
if(rows!==1740||wrongExp===0||wrongY===0||excluded!==3)throw Error("inventory");
console.log(JSON.stringify({rows,wrongExp,wrongY,excluded}));
