// Development-only checks; not a runtime field implementation.
import assert from 'node:assert/strict';
const gcd = (a,b) => { while (b) [a,b]=[b,a%b]; return a; };
let pairs=0, unitChecks=0, subMutations=0, unitMutations=0, nonDivisor=0;
for (let n=2n;n<=40n;n++) {
  for (let d=2n;d<=n;d++) {
    if (n%d !== 0n) {
      if ((n%n)%d !== n%d) nonDivisor++;
      continue;
    }
    for (let a=0n;a<=2n*n;a++) {
      if (gcd(a,n)===1n) { assert.notEqual(a%d,0n); unitChecks++; }
      if (a%n!==0n && a%d===0n) unitMutations++;
      for (let b=0n;b<=2n*n;b++) {
        const add=(a+b)%n, mul=(a*b)%n, sub=(a+n-b%n)%n;
        assert.equal(add%d,(a%d+b%d)%d);
        assert.equal(mul%d,(a%d*(b%d))%d);
        assert.equal((sub%d+b%d)%d,a%d);
        assert.equal(sub%d,(a%d+d-b%d)%d);
        if (((a>=b?a-b:0n)%n)%d !== sub%d) subMutations++;
        pairs++;
      }
    }
  }
}
assert.ok(subMutations>0 && unitMutations>0 && nonDivisor>0);
console.log(JSON.stringify({pairs,unitChecks,subMutations,unitMutations,nonDivisor}));
