import L4Factoidal.OWL.Anonymous2009Check

/-! Printed §11.2 conditions for anonymous individuals in the 2009
and 2012 Recommendations. Each pair uses the same axiom closure. -/
namespace L4Factoidal.OWL.Anonymous2009Check.Tests
open Struct L4Factoidal.RDF

private def a : WfIri := ⟨"urn:a",rfl⟩
private def b : WfIri := ⟨"urn:b",rfl⟩
private def p : ObjPropExpr := .prop ⟨"urn:p",rfl⟩
private def x := Individual.anon "x"
private def y := Individual.anon "y"
private def z := Individual.anon "z"
private def link (i j : Individual) := Axiom.objectPropertyAssertion [] p i j
private def note := Annotation.mk [.mk [] a (.anon "y")] b (.iri a)
private def doc (xs : List Axiom) : Ontology := { axioms := xs }
private def editions (xs : List Axiom) : Bool × Bool :=
  (check (doc xs),AnonymousCheck.check (doc xs))

-- Neither an empty closure nor an all-named one needs a root.
#guard editions [] == (true,true)
#guard editions [.sameIndividual [] [.named a,.named b]] == (true,true)

-- Four restricted forms, including nested anonymous values.
#guard !check (doc [.sameIndividual [] [.named a,x]])
#guard !check (doc [.differentIndividuals [] [x,.named b]])
#guard !check (doc [.negativeObjectPropertyAssertion [] p x (.named a)])
#guard !check (doc [.negativeObjectPropertyAssertion [] p (.named a) x])
#guard !check (doc [.negativeDataPropertyAssertion [] a x (Literal.string "v")])
#guard !check (doc [.differentIndividuals [note] [.named a,.named b]])
#guard !check (doc [.negativeObjectPropertyAssertion [note] p (.named a) (.named b)])

-- The second edition explicitly adds ObjectOneOf and ObjectHasValue.
private def enumeration := Axiom.classAssertion [] (.oneOf [x]) (.named a)
private def restriction := Axiom.hasKey [] (.complement (.someValuesFrom p (.hasValue p x))) [p] []
#guard editions [enumeration] == (true,false)
#guard editions [restriction] == (true,false)
#guard editions [.classAssertion [] (.oneOf [.named a]) x] == (true,true)

-- The witness forest must contain every asserted edge. Reverse
-- assertions and differently annotated copies count separately.
#guard check (doc [link x y,link x y,link y z])
#guard !check (doc [link x x])
#guard !check (doc [link x y,link y z,link z x])
#guard !check (doc [link x y,link y x])
#guard !check (doc [link x y,.objectPropertyAssertion [note] p x y])

-- Each vertex in busy has two distinct attachments. A label absent
-- from the axiom closure cannot be chosen as a witness.
private def busy (i : Individual) := [link i (.named a),link (.named b) i]
#guard editions (busy x) == (false,false)
#guard editions (busy x ++ busy y) == (false,false)
#guard !check (doc (busy x ++ [.classAssertion [] (.cls a) x]))
#guard !check { axioms := busy x, annotations := [note] }
#guard check (doc [link x (.named a),link x (.named a)])
#guard !check (doc [link x (.named a),link (.named a) x])

-- In 2009 the witness forest may connect x to a separate vertex y.
-- In 2012 x must have a suitable vertex in its own asserted component.
#guard editions (busy x ++ [.classAssertion [] (.cls a) y]) == (true,false)
#guard editions (busy x ++ [link y (.named a)]) == (true,false)
#guard editions (busy x ++ [link y z]) == (true,false)
#guard editions (busy x ++ [link x y]) == (true,true)
#guard editions (busy x ++ [link x y] ++ busy y) == (false,false)

-- A vertex can occur solely in an assertion subject, an annotation
-- value, an axiom annotation, or a nested class expression.
#guard check (doc (busy x ++ [.annotationAssertion [] a y (.iri a)]))
#guard check (doc (busy x ++ [.annotationAssertion [] a (.named b) (.anon "y")]))
#guard check (doc (busy x ++ [.declaration [note] .cls a]))
#guard check (doc (busy x ++ [.classAssertion [] (.complement (.oneOf [y])) x]))
#guard !check (doc (busy x ++ [enumeration,restriction]))

theorem presentation (o : Ontology) :
    check (doc (o.axioms.reverse ++ o.axioms)) = check o := by
  have same : (doc (o.axioms.reverse ++ o.axioms)).written.axioms = o.written.axioms := by
    simp [doc,Ontology.written]
  rw [Bool.eq_iff_iff,check_iff,check_iff,same]

#print axioms presentation
end L4Factoidal.OWL.Anonymous2009Check.Tests
