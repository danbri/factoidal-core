import L4Factoidal.OWL.DisjointBoundsWitness

/-! Countermodel checks with two disjoint successor sets.
A successful check rules out the proposed entailment. A false result
leaves it open. Each premise has to hold in the chosen interpretation. -/
namespace L4Factoidal.OWL.DisjointBoundsWitness.Tests
open L4Factoidal.RDF Struct

private def p := ObjPropExpr.prop ⟨"urn:p",rfl⟩
private def q := ObjPropExpr.prop ⟨"urn:q",rfl⟩
private def r := ObjPropExpr.prop ⟨"urn:r",rfl⟩
private def s := ObjPropExpr.prop ⟨"urn:s",rfl⟩
private def a := ClassExpr.cls ⟨"urn:A",rfl⟩
private def b := ClassExpr.cls ⟨"urn:B",rfl⟩
private def c := ClassExpr.cls ⟨"urn:C",rfl⟩
private def sub (x y : ObjPropExpr) := Axiom.subObjectPropertyOf [] (.single x) y
private def ran := Axiom.objectPropertyRange []
private def dis := Axiom.disjointClasses []
private def common := [sub p r,sub q r,ran p a,ran q b,dis [a,b]]
private def lo (n : Nat) (t : ObjPropExpr) := ClassExpr.minCard n t none
private def bound (cs : List ClassExpr) (d : ClassExpr) :=
  Axiom.subClassOf [] (.intersection cs) d
private def claim (n m k : Nat) := bound [lo n p,lo m q] (lo k r)
private def note := Annotation.mk [] ⟨"urn:tag",rfl⟩ (.iri ⟨"urn:value",rfl⟩)
private def decl := Axiom.declaration [] .objectProperty ⟨"urn:p",rfl⟩

-- The upper bound is tight. Magnitudes above machine width take
-- the same search path as small parameters.
#guard check common [claim 2 3 6]
#guard check common [claim 200 300 600]
#guard check common [claim 0 0 1]
#guard check common [claim 7 0 8]
#guard check common [claim 18446744073709551616 3 18446744073709551620]
#guard !check common [claim 2 3 5]
#guard !check common [claim 200 300 499]
#guard !check common [claim 0 0 0]
#guard !check common [claim 18446744073709551616 3 18446744073709551619]

-- One failed axiom suffices. Repetition and the order of conjunctions
-- do not change the evidence. An arbitrary target qualifier can only
-- reduce the number of matching successors, for every assignment.
#guard check (common ++ common.reverse) [decl,claim 2 3 6,claim 2 3 6]
#guard check common [claim 2 3 5,claim 2 3 6]
#guard check (decl :: common) [.subClassOf [note] (.intersection [lo 3 q,lo 2 p]) (lo 6 r)]
#guard check common [bound [lo 2 p,lo 3 q,lo 2 p,lo 1 q] (lo 6 r)]
#guard check common [bound [.minCard 2 p (some a),.exactCard 3 q (some b)] (lo 6 r)]
#guard check common [bound [.exactCard 2 p none,.minCard 3 q (some (.cls DS.thing))]
  (.minCard 6 r (some (.oneOf [.anon "shared"])))]
#guard !check common [decl,claim 2 3 5]
#guard !check common [bound [lo 2 p,lo 3 q,lo 4 q] (lo 6 r)]
#guard !check common [bound [lo 2 p,lo 3 q,.exactCard 1 p none] (lo 6 r)]
#guard !check common [bound [.minCard 2 p (some b),lo 3 q] (lo 6 r)]
#guard !check common [bound [lo 2 p,lo 3 q,.cls DS.nothing] (lo 6 r)]

-- Every premise is checked. An additional range, reversed inclusion
-- or unverified assertion cannot disappear from the premise set.
#guard check (dis [b,a,a] :: common) [claim 2 3 6]
#guard !check (ran p b :: common) [claim 2 3 6]
#guard !check (sub r p :: common) [claim 2 3 6]
#guard !check (sub q s :: common) [claim 2 3 6]
#guard !check (dis [a,b,c] :: common) [claim 2 3 6]
#guard !check (.classAssertion [] (.cls DS.nothing) (.anon "x") :: common) [claim 2 3 6]
#guard !check [ran p a,ran q a,dis [a,b]] [claim 2 3 6]
#guard !check [ran p a,ran q (.cls DS.thing)] [claim 2 3 6]
#guard !check [ran p a,ran q b] [bound [lo 2 p,lo 3 q] (lo 6 (.prop DS.topObject))]
#guard !check [ran (.prop DS.bottomObject) a,ran q b]
  [bound [lo 2 (.prop DS.bottomObject),lo 3 q] (lo 6 r)]

end L4Factoidal.OWL.DisjointBoundsWitness.Tests
