import L4Factoidal.OWL.NominalRelationCheck

/-! Examples of sufficient Direct Semantics entailment checks.
A refusal below means the procedure found no proof. -/

namespace L4Factoidal.OWL.NominalRelationCheck.Tests
open L4Factoidal.RDF Struct

private def iri : WfIri := ⟨"urn:rel:p",rfl⟩
private def p := ObjPropExpr.prop iri
private def q := ObjPropExpr.prop ⟨"urn:rel:q",rfl⟩
private def a := Individual.named ⟨"urn:ind:a",rfl⟩
private def b := Individual.named ⟨"urn:ind:b",rfl⟩
private def c := Individual.named ⟨"urn:ind:c",rfl⟩
private def cl : WfIri := ⟨"urn:class:A",rfl⟩
private def decl := Axiom.declaration [] .objectProperty iri
private def uniq := Axiom.objectPropertyCharacteristic [] .inverseFunctional p
private def sym := Axiom.objectPropertyCharacteristic [] .symmetric p
private def trans := Axiom.objectPropertyCharacteristic [] .transitive p
private def edge := Axiom.objectPropertyAssertion [] p
private def top := Axiom.classAssertion [] (.cls DS.thing)
private def hasEdge := Axiom.classAssertion [] (.someValuesFrom p (.cls DS.thing))
private def rangeOfP := Axiom.objectPropertyRange [] p
private def domainOfP := Axiom.objectPropertyDomain [] p
private def pair := ClassExpr.oneOf [a,b]

-- As in WebOnt-SymmetricProperty-002, with an extra individual in the
-- proposed domain, no distinctness axioms and a named range.
private def xs : List Axiom := [decl, .declaration [] .cls cl, uniq, rangeOfP (.cls cl),
  .equivalentClasses [] [.cls cl,pair], top a, top b, top c, edge a a, edge b b]
private def ys := [decl,sym,domainOfP (.oneOf [a,b,c]),top a,top b,top c,edge a a]
#guard check xs ys
#guard check (xs.reverse ++ xs) (ys ++ ys.reverse)
#guard check xs [sym, trans, rangeOfP (.oneOf [b,a,a]), domainOfP (.oneOf [b,b,a])]
#guard !check xs [domainOfP (.oneOf [a,c])]
#guard !check xs (edge c c :: ys)
#guard !check xs (ys ++ [.classAssertion [] (.cls cl) c])
#guard !check [rangeOfP pair,edge a a,edge b b] [sym]
#guard !check [uniq,rangeOfP pair,edge a a,edge a b] [sym]
#guard !check [uniq,edge a a,edge b b] [sym]
#guard !check [uniq,rangeOfP pair,edge a a,.objectPropertyAssertion [] q b b] [sym]
#guard !check [uniq,rangeOfP pair,edge a a,.objectPropertyAssertion [] (.inverse iri) b b] [sym]
#guard !check [uniq,rangeOfP (.cls cl),.subClassOf [] pair (.cls cl),edge a a,edge b b] [sym]

-- As in WebOnt-TransitiveProperty-002, including the existential goal.
private def ts := [decl,sym,rangeOfP pair,top a,top b,edge a a,edge b b]
private def us := [decl,trans,hasEdge a]
#guard check ts us
#guard check [sym,rangeOfP (.oneOf [b,a,a,b]),edge a a,edge b b] us
#guard check [sym,rangeOfP (.cls cl),.subClassOf [] (.cls cl) pair,edge a a,edge b b] us
#guard check [edge a b] [hasEdge a]
#guard !check [edge a b] [hasEdge b]
#guard !check ts (hasEdge c :: us)
#guard !check [sym,rangeOfP pair,edge a a] us
#guard !check [sym,rangeOfP (.oneOf [a,b,c]),edge a a,edge b b,edge c c] us
#guard !check [rangeOfP pair,edge a a,edge b b] us
#guard !check [sym,rangeOfP pair,edge a a,edge b b] [.objectPropertyCharacteristic [] .transitive q]

-- A structurally matching superclass may serve as the range bound.
-- Anonymous individuals share one assignment across all conclusions.
private def x := Individual.anon "x"
private def y := Individual.anon "y"
private def both := ClassExpr.intersection [.cls cl,.cls DS.thing]
private def reordered := ClassExpr.intersection [.cls DS.thing,.cls cl,.cls cl]
#guard check [uniq,rangeOfP both,.equivalentClasses [] [.oneOf [x,y],reordered],edge x x,edge y y]
  [sym,domainOfP (.oneOf [y,x]),edge x x,hasEdge y]
#guard check [] []
#guard check [] [decl,top x]
#guard !check [] [decl,top x,hasEdge x]

example {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D) {as bs : List Axiom}
    (h : check as bs = true) : DS.Entails v (fun a => a ∈ as) (fun a => a ∈ bs) :=
  sound v h

end L4Factoidal.OWL.NominalRelationCheck.Tests
