// Development-only bounded coordinate reconstruction comparator.
import assert from 'node:assert/strict'
let pairs=0,coords=0,wrong=0,nonunit=0
function egcd(a,b){
  let x=1,y=0
  while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}
  return [a,x]
}
for(let d=2;d<=48;d++)for(let z=0;z<d;z++){
  const [g,t]=egcd(z,d)
  if(g!==1){nonunit++;continue}
  const i=(t%d+d)%d
  assert.equal(i*z%d,1)
  pairs++
  for(let x=0;x<d;x++)for(const k of [2,3]){
    let n=x
    for(let j=0;j<k;j++)n=n*i%d
    assert(n>=0&&n<d)
    assert.equal(n,Number((BigInt(x)*BigInt(i)**BigInt(k))%BigInt(d)))
    for(let j=0;j<k;j++)n=n*z%d
    assert.equal(n,x)
    coords++
  }
  for(let j=0;j<d;j++)if(j!==i){assert.notEqual(j*z%d,1);wrong++}
}
assert.deepEqual({pairs,coords,wrong,nonunit},{pairs:711,coords:45924,wrong:22251,nonunit:464})
console.log(JSON.stringify({pairs,coords,wrong,nonunit}))
