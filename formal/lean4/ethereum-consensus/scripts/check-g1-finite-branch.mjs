// Independent affine oracle, test only.
const p=0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaabn;
const m=x=>(x%p+p)%p;
const G=[0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bbn,0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1n];
function inv(a){let b=p,x=1n,y=0n;a=m(a);while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("nonunit");return m(x)}
function add(A,B){if(!A)return B;if(!B)return A;const [a,b]=A,[c,d]=B;if(a===c&&m(b+d)===0n)return null;const k=m(a===c?3n*a*a*inv(2n*b):(d-b)*inv(c-a));const x=m(k*k-a-c);return [x,m(k*(a-x)-b)]}
const neg=([x,y])=>[x,m(-y)];
function dz([X,Y,Z],mut=false){return !Z||!Y||mut?0n:m(2n*Y*Z)}
function az(P,[x,y],mut=false){const [X,Y,Z]=P;if(mut)return 0n;if(!Z)return 1n;const H=m(x*Z*Z-X),R=m(y*Z*Z*Z-Y);return !H?(!R?dz(P):0n):m(Z*H)}
let doubles=0,mixes=0,mutDouble=0,mutMixed=0,finiteMix=0,finiteDouble=0;
let A=G;let points=[];for(let i=0;i<32;i++,A=add(A,G))points.push(A);points.push([0n,2n],[0n,p-2n],null);
for(const A of points)for(const z of [1n,2n,3n,p-1n,p/2n]){const P=A?[m(A[0]*z*z),m(A[1]*z*z*z),z]:[0n,1n,0n];const expected=add(A,A)!==null;if((dz(P)!==0n)!==expected)throw Error("double");doubles++;if(expected)finiteDouble++;if((dz(P,true)!==0n)!==expected)mutDouble++;for(const Q of A?[A,neg(A),G,points[5],[0n,2n]]:[G,points[5],[0n,2n]]){const expected=add(A,Q)!==null;if((az(P,Q)!==0n)!==expected)throw Error("mixed");mixes++;if(expected)finiteMix++;if((az(P,Q,true)!==0n)!==expected)mutMixed++;}}
let composites=0;for(const n of [4n,6n,8n,9n,10n,12n,15n])for(let a=1n;a<n;a++)for(let b=1n;b<n;b++)if(a*b%n===0n)composites++;
if(doubles!==175||mixes!==865||finiteDouble!==170||finiteMix!==690||mutDouble!==170||mutMixed!==690||composites!==55)throw Error("inventory");
console.log(JSON.stringify({doubles,mixes,finiteDouble,finiteMix,mutDouble,mutMixed,composites}));
