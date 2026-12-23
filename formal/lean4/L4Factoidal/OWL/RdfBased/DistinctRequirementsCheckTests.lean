/-
Controls for the disjoint-filler upper-bound refutation. A negative
check records a missed or inapplicable refutation and makes no
satisfiability claim.
-/
import L4Factoidal.OWL.RdfBased.DistinctRequirementsCheck

namespace L4Factoidal.OWL.RdfBased.DistinctRequirementsCheck.Tests
open L4Factoidal.RDF RL

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩

private def demand (name filler : String) (role : WfIri) : List Triple :=
  [⟨.bnode "A",rdfsSubClassOf,.bnode name⟩,
   ⟨.bnode name,owlOnProperty,.iri role⟩,
   ⟨.bnode name,owlSomeValuesFrom,.bnode filler⟩]

private def separated : List Triple :=
  [⟨.bnode "C",owlDisjointWith,.bnode "D"⟩,
   ⟨.bnode "D",owlDisjointWith,.bnode "E"⟩,
   ⟨.bnode "E",owlDisjointWith,.bnode "C"⟩]

private def requirements : List Triple :=
  [⟨.bnode "x",rdfType,.bnode "A"⟩,⟨.iri q,rdfsSubPropertyOf,.iri p⟩] ++
  demand "s" "C" p ++ demand "t" "D" p ++ demand "u" "E" q

private def bound (pred : WfIri) (n : String) (source : String := "x") : List Triple :=
  [⟨.bnode source,rdfType,.bnode "B"⟩,⟨.bnode "B",owlOnProperty,.iri p⟩,
   ⟨.bnode "B",pred,.literal ⟨⟨n,xsdNonNegativeInteger,none,none⟩,rfl⟩⟩]

private def three := requirements ++ separated
private def overflow := three ++ bound owlMaxCardinality "2"

-- No asserted property edge or target name is needed. A second
-- demand for the same filler is redundant, even under a new name.
#guard clash overflow
#guard clash (overflow.reverse ++ overflow)
#guard clash (overflow ++ demand "v" "C" p)
#guard clash (three ++ bound owlCardinality "2")
#guard !clash (three ++ demand "v" "C" p ++ bound owlMaxCardinality "3")
#guard !clash (three ++ bound owlCardinality "3")
#guard !clash (three ++ bound owlMinCardinality "2")
#guard !clash (three ++ bound owlMaxCardinality "2" "y")
#guard !clash (requirements ++ separated.tail ++ bound owlMaxCardinality "2")

-- Reversing subproperty inclusion would count an unwarranted edge.
#guard !clash (⟨.iri p,rdfsSubPropertyOf,.iri q⟩ ::
  overflow.filter (fun t => t.p != rdfsSubPropertyOf))

-- The zero boundary needs only one active existential. A universal
-- permits an empty extension. A large numeral should cost no search.
private def one : List Triple :=
  ⟨.bnode "x",rdfType,.bnode "A"⟩ :: demand "s" "C" p
#guard clash (one ++ bound owlMaxCardinality "0")
#guard !clash ((one.map fun t => if t.p == owlSomeValuesFrom then
  { t with p := owlAllValuesFrom } else t) ++ bound owlMaxCardinality "0")
#guard !clash (one ++ bound owlMaxCardinality "1000000000000")

end L4Factoidal.OWL.RdfBased.DistinctRequirementsCheck.Tests
