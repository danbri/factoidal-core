import assert from 'node:assert/strict'
const c=[0,0,0,0,0]
for(let d=2;d<19;d++) for(let z=0;z<d;z++)
for(let x=0;x<d;x++) for(let q=0;q<d;q++){
  const f=n=>(n%d+d)%d
  const scale=n=>f(z*n)
  const i=Array.from({length:d},(_,j)=>j).find(j=>scale(j)===1)
  const h=f(scale(scale(q))-x),t=f(scale(scale(scale(q)))-x)
  if(i!==undefined){
    const unscale=n=>f(i*n)
    const px=unscale(unscale(x)),py=unscale(unscale(unscale(x)))
    assert.equal(h===0,px===q)
    assert.equal(t===0,py===q)
    c[0]++; c[1]+=Number(h===0); c[2]+=Number(t===0)
    c[3]+=Number((t===0)!==(px===q))
  }else if(q!==x && scale(scale(q))===scale(scale(x))) c[4]++
}
assert.deepEqual(c,[17068,1242,1242,1840,5098])
console.log(c.join(','))
