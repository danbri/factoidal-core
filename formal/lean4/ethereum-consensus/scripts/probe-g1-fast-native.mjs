// Test-only source generator. Run from the consensus package root.
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {execFileSync} from 'node:child_process';
import {join} from 'node:path';
function generate(source,beta) {
  const anchor="def subgroupCheck (q : AffinePoint) : Bool :=\n  (orderLoop q 255 infinity).z == 0";
  if(source.split(anchor).length!==2)throw Error("expected exactly one subgroup entry point");
  const patch=`-- Test-only candidate, not the shipped module.
private def fastScalar : Nat := 0xd201000000010000 * 0xd201000000010000

private def fastLoop (q : AffinePoint) : Nat → Projective → Projective
  | 0, acc => acc
  | n+1, acc =>
    let d := double acc
    let next := if (fastScalar / 2^n) % 2 = 1 then addMixed d q else d
    fastLoop q n next

def subgroupCheck (q : AffinePoint) : Bool :=
  let s := fastLoop q 128 infinity
  let zz := sq s.z
  (s.z != 0) &&
    (s.x == mulF (mulF ${beta} q.x) zz) &&
    (s.y == mulF (subF 0 q.y) (mulF zz s.z))`;
  return source.replace(anchor,patch);
}
const beta="0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffe";
const path="G1PublicKey.lean";
const source=readFileSync(path,"utf8");
const pin=execFileSync("git",["hash-object",path],{encoding:"utf8"}).trim();
if(pin!=="c046f6d470909b6b65f90d3eebd16eb9fb435806")throw Error("unexpected G1 source pin; review before refreshing");
const out=process.argv[2];
if(!out)throw Error("provide temporary output directory");
const fast=generate(source,beta),bad=generate(source,"1");
let refused=0;
for(const invalid of ["",source+"\n"+source])try{generate(invalid,beta)}catch{refused++}
if(refused!==2||fast===source||bad===fast)throw Error("generator controls");
for(const [variant,body] of [["reference",source],["candidate",fast],["wrong-beta",bad]]){
  const dir=join(out,variant);
  mkdirSync(dir,{recursive:true});
  writeFileSync(join(dir,"G1PublicKey.lean"),body);
  writeFileSync(join(dir,"G1PublicKeyMain.lean"),readFileSync("G1PublicKeyMain.lean"));
}
console.log("Pinned source",pin,"two generator refusal controls passed");
