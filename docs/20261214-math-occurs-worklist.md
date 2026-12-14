# 14 December 2026: single-loop occurrence-search candidate

Landing record: https://github.com/danbri/factoidal-core/issues/1085#issuecomment-7686186876 . Base #1680 (9304c3b9873698a7fa63ce878b43815240c3db99) compiled all five differentiation accumulator theorems and three guards, each actual axiom report [propext], but the compiled recursion gate still reports ten findings: diffRowsRev replaced diffRows as a mutual-cycle finding. See https://github.com/danbri/factoidal-core/actions/runs/49195813784/job/151341378358 . No reduction credited for that change.

Source commit b6ccc1d89bb19313f0da19e91f88f7b2de4f4033; Math/Solve.lean blob f9bdd587c7a285ff5247c741ae2ba8d93d2c1a20 (before c75688f264f0633355c821d14e8b15ee6db15d78). Exact remote source readback matched. Keep the original mutually recursive occurrence specification; the new pending-expression list loop visits children in the same order, ignores operator names, preserves matrix-row content and short-circuits at a matching symbol. The well-founded sizeOf measure is not an executable fuel cap. Eight candidate statements (two size bounds, two original-list equations, the pending-list refinement and three compiler equalities), six concrete guards. All require actual Lean compilation; none are credited now. The compiled replacement reach and native gate are essential because the original mutual cycle remains in the specification.

Independent finite model: 2,996 trees, 83,888 comparisons, 374,432 decreasing abstract worklist steps, zero verdict discrepancies and zero non-decreasing abstract steps. Mutation counts: omit matrix children 9,252; omit vector children 9,252; consider application names 5,988; invert symbol equality 55,518. This checks the abstract algorithm, not Lean's generated sizeOf, proof terms, native code or resource behaviour. Reproduction below (JavaScript test-only model, not runtime code).

```js
const atom=[["sym","x"],["sym","y"],["sym","z"],["int",0],["rat",1,0],["bool",true]];
let trees=[...atom];
for(let d=0;d<2;d++){let old=trees;let a=[];for(let e of old){a.push(["app","x",[e]],["vec",[e]],["mat",[[],[e],[]]])}for(let e of old)for(let f of atom){a.push(["app","x",[e,f]],["vec",[f,e]],["mat",[[e],[],[f]]])}a.push(["app","x",[]],["vec",[]],["mat",[]],["mat",[[],[]]]);trees=old.concat(a)}
function original(e,x){switch(e[0]){case"sym":return e[1]===x;case"app":return e[2].some(k=>original(k,x));case"vec":return e[1].some(k=>original(k,x));case"mat":return e[1].some(row=>row.some(k=>original(k,x)));default:return false}}
function weight(e){switch(e[0]){case"app":return 1+listSize(e[2]);case"vec":return 1+listSize(e[1]);case"mat":return 1+e[1].reduce((s,r)=>s+1+listSize(r),1);default:return 1}}
function listSize(es){return es.reduce((s,e)=>s+1+weight(e),1)}
let steps=0;
function work(todo,x,mut=0){let pending=todo.slice();while(pending.length){let before=listSize(pending),[e,...rest]=pending;let t=e[0];if(t==="sym"&&(mut===4?e[1]!==x:e[1]===x))return true;if(mut===3&&t==="app"&&e[1]===x)return true;let kids=t==="app"?e[2]:t==="vec"?e[1]:t==="mat"?(mut===1?[]:e[1].flat()):[];if(mut===2&&t==="vec")kids=[];pending=kids.concat(rest);if(mut===0){steps++;if(listSize(pending)>=before)throw Error("measure")}}return false}
let count=0,mutations=[0,0,0,0],mismatch=0;for(const e of trees)for(const f of [null,...atom])for(const x of ["x","y","z","absent"]){const todo=f?[e,f]:[e];const v=todo.some(k=>original(k,x));count++;if(work(todo,x)!==v)mismatch++;for(let m=1;m<=4;m++)if(work(todo,x,m)!==v)mutations[m-1]++}
if(mismatch||mutations.some(n=>n===0))throw Error("model failed");
console.log({trees:trees.length,count,steps,mismatch,mutations});
```

Limits: flatten/append copies pending list prefixes, so peak memory and elapsed time require native comparison on deep and wide expressions; compiler/runtime remain trusted. Local Lean, Codex and shared coordination unavailable. No native claims, no new external dependency, no protocol change, no gate modification, no merge/release. Premerge and exact-head Linux build remain mandatory.
