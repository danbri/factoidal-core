import L4Factoidal.OWL.AnonymousCheck

/-! Anonymous individual controls for the printed conditions in
OWL 2 Structural Specification (2012), §11.2, including its examples.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure
-/
namespace L4Factoidal.OWL.AnonymousCheck.Tests
open Struct Struct.Structural L4Factoidal.RDF

private def doc (xs : List Axiom) : Ontology := { axioms := xs }
private def child : ObjPropExpr := .prop ⟨"urn:hasChild", rfl⟩
private def siblingName : WfIri := ⟨"urn:hasSibling", rfl⟩
private def sibling : ObjPropExpr := .prop siblingName
private def daughter : ObjPropExpr := .prop ⟨"urn:hasDaughter", rfl⟩
private def francis : WfIri := ⟨"urn:Francis", rfl⟩
private def meg : WfIri := ⟨"urn:Meg", rfl⟩
private def chris : WfIri := ⟨"urn:Chris", rfl⟩
private def stewie : WfIri := ⟨"urn:Stewie", rfl⟩
private def a := Individual.anon "a1"
private def b := Individual.anon "b1"
private def c := Individual.anon "b2"
private def d := Individual.anon "b3"
private def m := Individual.named meg
private def n := Individual.named chris
private def tag := Annotation.mk [] meg (.iri chris)
private def note := Annotation.mk [] chris (.iri meg)
private def nested := Annotation.mk [.mk [] meg (.anon "x")] chris (.iri meg)
private def literal := Literal.string "child"

/-! ## Axiom and class expression positions -/

#guard check {}
#guard check (doc [.sameIndividual [tag] [m, n], .differentIndividuals [] [m, n],
  .negativeObjectPropertyAssertion [] child m n, .negativeDataPropertyAssertion [] meg m literal])
#guard !check (doc [.sameIndividual [] [a, m]])
#guard !check (doc [.differentIndividuals [] [m, a]])
#guard !check (doc [.negativeObjectPropertyAssertion [] child a m])
#guard !check (doc [.negativeObjectPropertyAssertion [] child m a])
#guard !check (doc [.negativeDataPropertyAssertion [] meg a literal])
#guard !AnonymousPositions.check (doc [.sameIndividual [nested] [m, n]])
#guard !check (doc [.negativeDataPropertyAssertion [nested] meg m literal])
#guard check (doc [.classAssertion [nested] (.cls chris) a, .dataPropertyAssertion [] meg a literal,
  .annotationAssertion [] meg a (.anon "x")])

private def restriction (i : Individual) : ClassExpr :=
  .complement (.minCard 0 child (some (.union [.cls stewie, .hasValue sibling i])))

#guard check (doc [.classAssertion [] (restriction m) a])
#guard !check (doc [.classAssertion [] (restriction a) m])
#guard !check (doc [.hasKey [] (.allValuesFrom child (.oneOf [n, a])) [child] []])
#guard !check (doc [.disjointUnion [] meg [.cls stewie, .someValuesFrom child (.oneOf [a])]])
-- The independent arity condition rejects an empty SameIndividual.
-- Anonymous positions alone neither require operands nor skip malformed trees.
#guard check (doc [.sameIndividual [] []])
#guard !check (doc [.sameIndividual [] [a]])

/-! ## Adjacency, forest and uniqueness -/

private def bc := Axiom.objectPropertyAssertion [] sibling b c
private def cd := Axiom.objectPropertyAssertion [] sibling c d
private def db := Axiom.objectPropertyAssertion [] sibling d b
private def tree := doc [bc, cd]
private def triangle := doc [bc, cd, db]
private def loop := doc [.objectPropertyAssertion [] child a a]
private def parallel := doc [.objectPropertyAssertion [] child b c,
  .objectPropertyAssertion [] daughter b c]

#guard check tree
#guard (AnonymousEdges.edges tree).contains ("b2", "b1")
#guard !forest triangle && AnonymousEdges.unique triangle && !check triangle
#guard !forest loop && AnonymousEdges.unique loop && !check loop
#guard forest parallel && !AnonymousEdges.unique parallel && !check parallel
#guard !check (doc [bc, .objectPropertyAssertion [] sibling c b])
#guard !check (doc [bc, .objectPropertyAssertion [] (.inverse siblingName) c b])
#guard (AnonymousEdges.edges (doc [.negativeObjectPropertyAssertion [] child b c])).isEmpty

private def annotated (anns : List Annotation) := Axiom.objectPropertyAssertion anns sibling b c

#guard check (doc [bc, bc, cd, cd])
#guard check (doc [annotated [tag, note], annotated [note, tag, note]])
#guard !check (doc [annotated [tag], annotated [note]])
#guard !check (doc [annotated [tag], bc])

/-! ## Attachments and connected components -/

private def parent := Axiom.objectPropertyAssertion [] child (.named francis) a
private def first := Axiom.objectPropertyAssertion [] child a m
private def family := [parent, first, .objectPropertyAssertion [] child a n,
  .objectPropertyAssertion [] child a (.named stewie)]
private def rolled := Axiom.classAssertion [] (.someValuesFrom child (.intersection
  [.hasValue child m, .hasValue child n, .hasValue child (.named stewie)])) (.named francis)

-- In the Francis example the printed final bullet fails on the isolated
-- vertex a1. The subsequent prose describes it as a positive example.
#guard (AnonymousEdges.edges (doc family)).isEmpty
#guard (AnonymousEdges.names (doc family)) == ["a1"]
#guard AnonymousPositions.check (doc family) && forest (doc family) && AnonymousEdges.unique (doc family)
#guard !attachments (doc family) && !check (doc family)
#guard check (doc [rolled])

#guard check (doc [parent, parent])
#guard !check (doc [parent, first])
#guard !check (doc [first, .objectPropertyAssertion [] child m a])
#guard !check (doc [first, .objectPropertyAssertion [tag] child a m])
#guard check (doc [first, .objectPropertyAssertion [] child b m])

-- Each tree needs a witness. One clean component cannot witness for
-- another. Adding a free neighbour to a1 repairs the failing component.
private def leaves : List Axiom := [.objectPropertyAssertion [] child a (.anon "a2"), bc, cd]
#guard !attachments (doc (family ++ [bc, cd]))
#guard check (doc (family ++ leaves))

-- A witness can be several edges away. Adding its second attachment
-- leaves no suitable vertex anywhere in this component.
private def busy (i : Individual) := [Axiom.objectPropertyAssertion [] child m i,
  .objectPropertyAssertion [] child i n]
private def path := [bc, cd] ++ busy b ++ busy c
#guard check (doc path)
#guard check (doc (.objectPropertyAssertion [] child m d :: path))
#guard !check (doc (path ++ busy d))

theorem presentation (o : Ontology) :
    check (doc (o.axioms.reverse ++ o.axioms)) = check o := by
  have same : (ontologyId (doc (o.axioms.reverse ++ o.axioms)).written).axioms =
      (ontologyId o.written).axioms := by simp [ontologyId, Ontology.written, doc]
  apply Bool.eq_iff_iff.mpr
  rw [check_iff, check_iff, same]

#print axioms presentation
end L4Factoidal.OWL.AnonymousCheck.Tests
