# Numeric approximation worklist candidate — 14 December 2026

Parent fe4612159f7c17838379bdef36537abeb71c85c9 (#1684); exact implementation 5efd5e43b6537f737a7066dfeb3c65980af3e212; Solve blob 731d7efdd972af1360a724c49448bebba579ac99. Claim #1085 comment 7691888998. The original evaluator, dispatcher and retained statements/guards are unchanged (removing the insertion reproduces parent source byte-for-byte). Reuses the worklist proof structure checked in Units.lean on #1684. The new twelve theorem statements and six guards have **not** yet been compiled. This is a draft candidate; not protocol functionality.

Parent exact workflow 49232421586/job/151459220139 compiled, passed hygiene and claims checks, and failed only the compiled recursion gate: six names remain (exprOfFuel, approx, diffRowsRev, expandE, expandL, coreOperator). All 22 other observed workflows passed. No reduction below six credited. This candidate targets approx alone, leaves the Float operations and original evaluation order/refusal semantics unchanged, inserts the replacement before approxL. The weight is proof-only, not a runtime limit. Native compiler reach, proof axioms, native memory/timing, retained regressions, premerge and exact-head Linux gate outstanding. No shared build access or local Lean compiler. No new dependencies or gate changes.

## Independent abstract traversal test

Executed test-only JavaScript model of the recursive and explicit-stack traversals, not Lean code or an oracle for Lean Float transcendental operations. Both use the same numeric dispatcher; signed zero and NaN compared via Object.is; ordered leaf traces compared. Mutation controls: reverse visits, reverse consumed arguments, swallow refused leaf, duplicate argument, drop argument. Result: {"cases":89524,"fail":0,"mutations":[48359,1239,23692,1697,9117],"steps":1828715,"wide":10000}. The decreasing step counter excludes early refusals and includes mutant and wide traversals. The model size is abstract; the actual sizeOf proof still needs kernel checking. No performance claim.

Run the following with Node (or a JS evaluator) independently:

```js
function model(){
const ops=["plus","times","minus","divide","power","root","sin","cos","tan","exp","ln","abs","unknown"];
function apply(f,a){
 const n=a.length,x=a[0],y=a[1];
 switch(f){
 case "plus":return a.reduce((p,q)=>p+q,0);
 case "times":return a.reduce((p,q)=>p*q,1);
 case "minus":return n===1?-x:n>1?a.slice(1).reduce((p,q)=>p-q,x):null;
 case "divide":return n===2&&y!==0?x/y:null;
 case "power":return n===2?Math.pow(x,y):null;
 case "root":return n===1&&!(x<0)?Math.sqrt(x):n===2&&!(y<0)&&x!==0?Math.pow(y,1/x):null;
 case "sin":case "cos":case "tan":case "exp":case "abs":return n===1?Math[f](x):null;
 case "ln":return n===1&&!(x<=0)?Math.log(x):null;
 default:return null;}
}
const leaf=(e,u)=>e[0]==="i"?e[1]:e[0]==="r"?e[2]===0?null:e[1]/e[2]:e[0]==="s"?u[e[1]]:null;
const size=e=>e[0]==="a"?2+e[2].reduce((a,x)=>a+size(x)+1,0):1;
function ref(e,u,trace){if(e[0]!=="a"){trace.push(e);return leaf(e,u)}const a=[];for(const c of e[2]){let v=ref(c,u,trace);if(v===null)return null;a.push(v)}return apply(e[1],a)}
let steps=0;
function work(e,u,trace,mut=0){const todo=[["v",e]],vals=[];let weight=2*size(e)+1;while(todo.length){let [kind,obj,args]=todo.pop(),w=weight;if(kind==="v"){weight-=2*size(obj)+1;if(obj[0]==="a"){let a=obj[2];todo.push(["f",obj[1],a.length]);weight++;let order=mut===1?a.slice().reverse():a;for(let i=order.length-1;i>=0;i--){todo.push(["v",order[i]]);weight+=2*size(order[i])+1}}
else{trace.push(obj);let v=leaf(obj,u);if(v===null&&mut!==3)return null;vals.push(v===null?0:v)}}
else{weight--;let v=vals.splice(vals.length-args,args);if(mut===2)v.reverse();if(mut===4&&v.length>1)v[1]=v[0];if(mut===5&&v.length)v.pop();let a=apply(obj,v);if(a===null)return null;vals.push(a)}if(!(weight<w))throw Error("nondecreasing");steps++}if(vals.length!==1)throw Error("stack shape");return vals[0]}
let seed=918235;function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
const leaves=[["i",0],["i",-2],["i",1],["i",3],["i",1e16],["i",-1e16],["r",1,3],["r",1,0],["s",0],["s",1],["b",true],["v",[]],["m",[]]];
function gen(d){if(d===0||rng(5)===0)return leaves[rng(leaves.length)];const n=rng(5);return ["a",ops[rng(ops.length)],Array.from({length:n},()=>gen(d-1))]}
const expr=[];for(const o of ops){expr.push(["a",o,[]]);for(const a of leaves){expr.push(["a",o,[a]]);for(const b of leaves)expr.push(["a",o,[a,b]])}}
for(let i=0;i<20000;i++)expr.push(gen(5));
expr.push(["a","minus",[["i",10],["i",3],["i",2]]],["a","plus",[["i",1e16],["i",-1e16],["i",1]]]);
let cases=0,mutations=[0,0,0,0,0],fail=0;const equal=(v,w,a,b)=>Object.is(v,w)&&JSON.stringify(a)===JSON.stringify(b);
for(const e of expr)for(const u of [[null,2],[3,-0],[Infinity,NaN],[-2,1e-300]]){let a=[],b=[],v=ref(e,u,a),w=work(e,u,b);cases++;if(!equal(v,w,a,b))fail++;for(let m=1;m<=5;m++){let t=[];if(!equal(v,work(e,u,t,m),a,t))mutations[m-1]++}}
const wide=work(["a","plus",Array.from({length:10000},()=>["i",1])],[],[]);
if(fail||mutations.some(n=>!n)||wide!==10000)throw Error("model failure");
return {cases,fail,mutations,steps,wide};
}
console.log(model())
```
