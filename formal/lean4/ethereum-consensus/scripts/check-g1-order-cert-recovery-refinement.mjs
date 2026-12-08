import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
// Development-only independent arithmetic models, never runtime answers.
const p=BigInt("0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab"), e=(p+1n)/4n;
function loop(a,k){let acc=1n;for(let i=0;i<381;i++){if(k%2n===1n)acc=acc*a%p;a=a*a%p;k/=2n;}return acc}
function pow(a,k){let acc=1n;for(const bit of k.toString(2)){acc=acc*acc%p;if(bit==="1")acc=acc*a%p;}return acc}
let ys=[0n,1n,2n,p-1n,p-2n],y=1436n;
for(let i=0;i<256;i++){y=(y*6364136223846793005n+1442695040888963407n)%p;ys.push(y)}
let rows=[],accepted=0,nonres=0,wrong=0;
for(const a of [...ys.map(y=>y*y%p),...Array.from({length:256},(_,i)=>BigInt(i)),...ys.map(x=>(x*x*x+4n)%p)]){
  const root=loop(a,e),valid=root*root%p===a;
  assert.equal(root,pow(a,e));
  assert.equal(valid,a===0n||pow(a,(p-1n)/2n)===1n);
  accepted+=+valid;nonres+=+!valid;wrong+=+(valid&&loop(a,e+1n)**2n%p!==a);
  rows.push(`${a}:${root}:${+valid}`);
}
assert(ys.every(y=>y===0n||pow(y,p-1n)===1n));
assert.deepEqual([rows.length,ys.length,accepted,nonres,wrong],[778,261,514,264,509]);
const digest=createHash('sha256').update(rows.join('\n')).digest('hex');
assert.equal(digest,'bd531c8dd5d1cc88e7a629deb987bac1038048ce40d08f921d18844ce0b2a3fd');
console.log(JSON.stringify({cases:rows.length,witnesses:ys.length,accepted,nonres,wrong,digest}));
