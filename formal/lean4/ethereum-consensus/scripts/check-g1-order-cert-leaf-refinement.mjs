// Test-only independent model; no protocol runtime code.
function full(q, mode = "normal") {
  if (mode !== "noLowerBound" && q < 2) return false;
  for (let d = 2; d < q; d++) {
    if (mode === "skipEven" && d % 2 === 0) continue;
    if (mode === "omitLast" && d === q - 1) continue;
    if (q % d === 0) return false;
  }
  return true;
}
function oracle(q, strict = false) {
  if (q < 2) return false;
  for (let d = 2; strict ? d*d < q : d*d <= q; d++) {
    if (q % d === 0) return false;
  }
  return true;
}
let cases = 0, primes = 0, lower = 0, even = 0, square = 0, last = 0;
for (let q = 0; q <= 1024; q++) {
  const expected = oracle(q);
  if (full(q) !== expected) throw new Error("leaf mismatch " + q);
  cases++;
  primes += Number(expected);
  lower += Number(full(q, "noLowerBound") !== expected);
  even += Number(full(q, "skipEven") !== expected);
  square += Number(oracle(q, true) !== expected);
  last += Number(full(q, "omitLast") !== expected);
}
for (const q of [2,73,97,89]) if (!full(q)) throw new Error("actual leaf rejected");
if (lower !== 2 || even === 0 || square === 0 || last !== 0) throw new Error("mutation gate");
console.log(JSON.stringify({cases,primes,lower,even,square,last,actualLeaves:4}));
