// Independent integer recurrence test; development only.
function checkScalarModel(){
  const order=0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n;
  const values=[0n,1n,2n,255n,order-1n,order,1n<<381n];
  let rows=0,mutation=0;
  for(let n=0;n<=255;n++){
    const mask=(1n<<BigInt(n))-1n;
    for(const k of values){
      let actual=k,wrong=k;
      for(let j=n-1;j>=0;j--){
        actual=2n*actual+((order>>BigInt(j))&1n);
        wrong=2n*wrong+((order>>BigInt(n-1-j))&1n);
      }
      const expected=(k<<BigInt(n))+(order&mask);
      if(actual!==expected)throw Error("scalar suffix mismatch");
      if(wrong!==expected)mutation++;
      rows++;
    }
  }
  if(rows!==1792||mutation===0)throw Error("inventory or bit-order mutation");
  return {rows,mutation,fullScalar:order.toString(16)};
}
const result=checkScalarModel();
if(result.mutation!==1771)throw Error('mutation inventory');
console.log(JSON.stringify(result));
