// Test-only branch discriminants versus independent affine group arithmetic.
const p=0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaabn;
const mod=x=>(x%p+p)%p;
const sub=(a,b)=>(a+p-b%p)%p;
const G=[0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bbn,0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1n];
function inv(a){let b=p,x=1n,y=0n;a=mod(a);while(b){const q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y];}if(a!==1n)throw Error("nonunit");return mod(x);}
const neg=([x,y])=>[x,mod(-y)];
function add(A,B){if(!A)return B;if(!B)return A;const [a,b]=A,[c,d]=B;if(a===c&&mod(b+d)===0n)return null;const m=mod(a===c?3n*a*a*inv(2n*b):(d-b)*inv(c-a));const x=mod(m*m-a-c);return [x,mod(m*(a-x)-b)];}
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
function branch([X,Y,Z],[x,y],mut=false){if(!Z)return "lift";const u=mod(x*Z*Z),s=mod(y*Z*Z*Z);const h=sub(u,X),r=sub(s,Y);if(!h)return ((r===0n)!==mut)?"double":"infinity";return "generic";}
let residues=0,mutResidues=0,points=0,mutBranches=0;
const bounds=[0n,1n,2n,3n,p/2n,p-3n,p-2n,p-1n];
for(const a of bounds)for(const b of bounds){const expected=a===b;if((sub(a,b)===0n)!==expected)throw Error("sub equality");if((mod(a+b)===0n)!==expected)mutResidues++;residues++;}
let A=G;
for(let i=0;i<24;i++,A=add(A,G)){const B=add(A,G);for(const z of [1n,2n,3n,p-1n,p/2n]){const P=[mod(A[0]*z*z),mod(A[1]*z*z*z),z];for(const Q of [A,neg(A),B]){const expected=eq(A,Q)?"double":add(A,Q)===null?"infinity":"generic";if(branch(P,Q)!==expected)throw Error("branch");if(branch(P,Q,true)!==expected)mutBranches++;points++;}}}
if(residues!==64||points!==360||mutResidues!==13||mutBranches!==240)throw Error("inventory");
console.log(JSON.stringify({residues,mutResidues,points,mutBranches}));
