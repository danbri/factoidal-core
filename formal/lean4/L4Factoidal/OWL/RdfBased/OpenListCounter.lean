/-
A countermodel test for OWL 2 RDF-Based Semantics (2012), Table 5.13.
In this interpretation rdf:first and rdf:rest both denote rdf:type.
A plan preserves all three names. The check requires a ground claim
of functionality, so no choice of blank nodes can make it true.
-/
import L4Factoidal.OWL.RdfBased.AliasSearch
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenList

namespace L4Factoidal.OWL.RdfBased.OpenListCounter
open L4Factoidal.RDF RL Model.Expanded

private def claim (u : WfIri) : Triple :=
  ⟨.iri u,rdfType,.iri owlFunctionalProperty⟩

def check (ys : List Triple) : Bool :=
  decide (claim rdfFirst ∈ ys ∨ claim rdfRest ∈ ys)

theorem check_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,decide_eq_true_eq,same]

/-- The class extension of owl:FunctionalProperty omits rdf:type.
The characteristic proofs check this mask against the actual relation. -/
private theorem not_functional {M : Family} (lit : WfLiteral → U M) :
    ¬ (model M lit).iext (prop 0) (prop 0) (cls 9) := by
  intro hit
  have absent : ¬ Model.Mem (Model.ext 9) (Model.pp 0) := by
    unfold Model.Mem
    decide +kernel
  exact absent ((classOf lit 9 _).mp hit)

theorem refutes {M : Family} (lit : WfLiteral → U M) (plan : AliasSearch.Plan)
    {ys : List Triple} (ok : check ys = true) :
    ¬ GraphDen.Satisfies (Rename.rename (OpenList.interp lit) plan.change) (.ofList ys) := by
  rintro ⟨_,holds⟩
  rcases of_decide_eq_true ok with first | rest
  · exact not_functional lit (holds _ first)
  · exact not_functional lit (holds _ rest)

#guard check [claim rdfFirst]
#guard check [claim rdfRest,claim rdfRest]
#guard !check []
#guard !check [claim rdfType,⟨.iri rdfFirst,rdfType,.iri owlInverseFunctionalProperty⟩]
#guard !check [⟨.bnode "x",rdfType,.iri owlFunctionalProperty⟩]

#print axioms check_congr
#print axioms refutes
end L4Factoidal.OWL.RdfBased.OpenListCounter
