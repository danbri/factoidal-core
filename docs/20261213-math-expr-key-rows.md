# Matrix key traversal — 13 December 2026

Parent #1085, #1593, #725; base `ef99905e70f6e6825bb9b1f8176520418e065001` (#1662), Simplify source blob `774e357328461236f8d7fc2de8086c7734151bcc`.
Combined candidate: 22/23 workflows passed; https://github.com/danbri/factoidal-core/actions/runs/49084587517/job/150987018914 failed only the compiled recursion gate (14 findings). The separate ICC assurance and WAG dataflow failures on #1661 did not recur on #1662.

The former `exprKeyRows` is in the mutual block and appends each row's vector key to its recursively computed suffix. Compute the same row keys with `List.map exprKeyList` (the nested map shape compiled in Subst/Simplify/Expand), then join in the original right-associated order using reverse/foldl. Preserve the matrix tag, row tag, empty rows and trailing comma. The actual matrix arm and public row-key function share the same helper.

Candidate theorem obligations (not compiled here): `exprKeyRows_nil`, `exprKeyRows_cons`, `exprKeyRows_eq_foldr`, `exprKey_mat_rows`. Actual axiom reports requested in source; none claimed yet. Three Lean guards are added, not run here. Nested recursion termination and generated C must be checked by hosted CI; the preceding map changes are precedent, not evidence of this revision. No claim of key injectivity, stack bound on exprKeyList or resource bound on string construction.

Independent abstract string model (JavaScript test only, not implementation); 19608 comparisons passed, three mutants detected on 19152, 19607, 10277 cases respectively. Reproduce by running the following as the body of a JavaScript function:

```js
const alphabet = ["", "3s:x,", "0i:7,", "6m:[5v:[],],", "],", "3s:💡,", "a,b"];
const wrap = s => "5v:[" + s + "],";
const ref = xs => xs.length ? wrap(xs[0]) + ref(xs.slice(1)) : "";
const impl = xs => [...xs].reverse().reduce((acc,k) => wrap(k) + acc, "");
const mutants = [
  xs => xs.reduce((acc,k) => wrap(k) + acc, ""),
  xs => [...xs].reverse().reduce((acc,k) => "5v:[" + k + "]" + acc, ""),
  xs => impl(xs.filter(k => k !== ""))
];
let cases=0, rejected=mutants.map(()=>0);
function visit(xs) {
  const want=ref(xs);
  if(impl(xs)!==want) throw Error("model disagreement");
  cases++;
  mutants.forEach((m,i)=>{if(m(xs)!==want) rejected[i]++});
  if(xs.length<5) for(const k of alphabet) visit([...xs,k]);
}
visit([]);
if(rejected.some(n=>n===0)) throw Error("mutation survived");
return {cases,rejected};
```

No Lean compiler, repository worktree, shared Mac coordination log, premerge, or exact-head Linux dispatch available here. Git objects only; no protocol, dependencies, gate or allowlist changes. Before landing: compile and audit actual theorem axioms, check generated recursion report, run retained core/native/proof suites and full Linux/premerge under existing coordination. No release. No native timings measured.
