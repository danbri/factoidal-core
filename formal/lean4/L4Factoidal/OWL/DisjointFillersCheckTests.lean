/-
Controls for cardinality clashes from pairwise disjoint fillers.
-/
import L4Factoidal.OWL.DisjointFillersCheck

namespace L4Factoidal.OWL.DisjointFillersCheckTests
open L4Factoidal.RDF Struct DisjointFillersCheck

private def r : ObjPropExpr := .prop ⟨"urn:r",rfl⟩
private def back : ObjPropExpr := .prop ⟨"urn:back",rfl⟩
private def p : WfIri := ⟨"urn:p",rfl⟩
private def s : ClassExpr := .cls ⟨"urn:S",rfl⟩
private def a : ClassExpr := .cls ⟨"urn:A",rfl⟩
private def b : ClassExpr := .cls ⟨"urn:B",rfl⟩
private def c : ClassExpr := .cls ⟨"urn:C",rfl⟩
private def d : ClassExpr := .cls ⟨"urn:D",rfl⟩
private def e : ClassExpr := .cls ⟨"urn:E",rfl⟩
private def f : ClassExpr := .cls ⟨"urn:F",rfl⟩

private def require (u : ClassExpr) := Axiom.classAssertion [] u (.anon "i")
private def sub := Axiom.subClassOf []
private def equiv (u v : ClassExpr) := Axiom.equivalentClasses [] [u,v]
private def apart := [sub a (.complement (.union [b,c,d,e])),
  sub b (.complement (.union [c,d,e])),sub c (.complement (.union [d,e])),sub d (.complement e)]
private def needs (cs : List ClassExpr) (n : Nat) :=
  equiv s (.intersection (cs.map (.someValuesFrom r) ++ [.maxCard n r none]))
private def theory (cs : List ClassExpr) (n : Nat) := require s :: needs cs n :: apart

#guard check (theory [a,b,c] 2)
#guard !check (theory [a,b,c] 3)
#guard !check (theory [a,b,a,b] 2)
#guard !check (needs [a,b,c] 2 :: apart)
#guard !check (require s :: needs [a,b,c] 2 :: apart.tail)
#guard check (require (.intersection [.someValuesFrom r a, .someValuesFrom r b,
  .exactCard 1 r none]) :: apart)
#guard !check (require (.intersection [.someValuesFrom r a, .someValuesFrom r b,
  .maxCard 1 r (some f)]) :: apart)

-- A stronger restriction can share the witness of a weaker one.
private def more (cs : List ClassExpr) := cs ++ cs.map fun u => .intersection [u,f]
#guard !check (theory (more [a,b,c]) 3)
#guard check (theory (more [a,b,c] ++ [d]) 3)
#guard !check (theory (more [a,b,c,d]) 4)
#guard check (theory (more [a,b,c,d] ++ [e]) 4)
#guard check (theory (more [a,b,c,d] ++ [e]) 4).reverse
#guard !check (theory (more [a,b,c,d,e]) 5)

private def atChild (n : Nat) : ClassExpr :=
  .intersection [.someValuesFrom r a, .maxCard n r none]
private def source (q : ObjPropExpr) (u : ClassExpr) :=
  equiv s (.intersection [b,.someValuesFrom q u])
private def inv := Axiom.inverseObjectProperties [] back r
private def linked := require s :: source back (atChild 1) :: apart
#guard !check linked
#guard check (inv :: linked)
#guard check (.inverseObjectProperties [] r back :: linked)
#guard check (require s :: source (.inverse ⟨"urn:r",rfl⟩) (atChild 1) :: apart)
#guard !check (require s :: source back (atChild 2) :: inv :: apart)

-- Disjointness also follows from an upper and a lower data bound.
-- The distinct property names back and r are related by an axiom.
private def nested := [require s,source back c,inv,equiv c (atChild 1),
  sub a d,equiv d (.intersection [e,f]),equiv e (.dataExactCard 0 p none),
  equiv b (.dataMinCard 1 p none)]
#guard check nested
#guard check (nested.reverse ++ nested)
#guard !check nested.dropLast
#guard !check (equiv b (.dataMinCard 0 p none) :: nested.dropLast)
#guard !check (equiv b (.minCard 1 r none) :: nested.dropLast)

end L4Factoidal.OWL.DisjointFillersCheckTests
