# 14 December 2026 — explicit matrix recursion measure

Landing [1085](https://github.com/danbri/factoidal-core/issues/1085); strict client [725](https://github.com/danbri/factoidal-core/issues/725) and execution [652](https://github.com/danbri/factoidal-core/issues/652) remain open.

[PR 1690](https://github.com/danbri/factoidal-core/pull/1690) head 6a562bbae007dfde96f7f7f0743b16e2b6a19d16 failed [corpus compilation](https://github.com/danbri/factoidal-core/actions/runs/49308973086/job/151721044282) at Math/Diff.lean:47:4: failed to eliminate the recursive application `diffList x row`, no decreasing measure inferred. The five matrix reports contain sorryAx and are rejected. All 22 other workflows passed. Downstream proof hygiene and compiled recursion gate skipped. Retain [1688](https://github.com/danbri/factoidal-core/pull/1688) as compiling fallback, with four confirmed findings.

[Pre-code model and claim](https://github.com/danbri/factoidal-core/issues/1085#issuecomment-7703550003). Implementation 97933c73adb41684ec2ecc9b4f307304ec2d2988, Diff.lean blob 62eb688a647d684d7e7b6217f8ac12b0f1fc5bbb. Use List.attach to make row membership available to a new strict size lemma, and explicit remaining-input size measures for the three mutually recursive definitions. The growing product prefix is excluded. Use List.attach_map_val in the existing linkage proof (signature checked in the pinned Lean 4.33.1 standard library). All five prior statements and four guards retained, six proposed axiom reports including the new private lemma. All nonmatrix derivative rule bodies unchanged. Inverse source edits and byte-for-byte connector readback passed.

Test-only model at exact retained blob 99c916f8aa6ed736a1c82abb76a6a18c6e43aad5 (`tests/math/diff-row-map-model.mjs`) re-executed in isolated JavaScript: 99,960 prefix and 7,140 matrix comparisons, zero discrepancies; six mutations detected in 76,440, 55,440, 20,790, 20,748, 92,820 and 99,918 cases respectively. 20,000-row abstract stress passed. Additional abstract positive constructor-weight measure check, not Lean sizeOf execution: 648 selected rows from 216 triples of six sample rows, all smaller than the matrix. Three deliberately nondecreasing measures rejected in all 648 cases. Reproduction:

```js
const cases=[[],[1],[1,2],[1,1],[1,2,3],[3,1,2]];
const rowSize=r=>1+r.reduce((s,x)=>s+1+x,0);
let n=0;
for(const a of cases)for(const b of cases)for(const c of cases){
  const rows=[a,b,c];
  const total=2+rows.reduce((s,r)=>s+1+rowSize(r),0);
  for(const r of rows){
    const x=rowSize(r);
    if(!(x<total)||x<x||total<x||total<total)throw Error("measure");
    n++;
  }
}
if(n!==648)throw Error("inventory");
```

This does not establish elaboration, Lean termination, compiled replacement reach or runtime stack usage. Actual kernel, six axiom reports, retained guards, fresh recursion/reach gate and native timing/memory remain required. No local Lean or Lake, network git, shared Mac lock/coordination log or worker access. No shared build dispatch; no premerge or exact-head Linux pass. No protocol, dependency, gate or release change.

Current main observed 7e814731cd8b4588322f1d1a0fb59ee5a2d82a11. Both historical integration tips (9bb505b89e20ca8a3fafcd4e21886a902e0c8ee2 and d747b292dcf3c36d129f7776650c8e4860f0cdf7) checked as ancestors (see landing comment for exact pins). Subsequent Cancun integration remains unmerged.
