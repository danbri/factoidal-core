/-
Controls for the reader's two global checks. In particular, a blank
subject does not by itself enable an expression or an annotated axiom.
-/
import L4Factoidal.OWL.MappingPriorityCheck

namespace L4Factoidal.OWL.Mapping.Match.PriorityTests
open L4Factoidal.RDF Struct

private def p : WfIri := ⟨"urn:parent", rfl⟩
private def q : WfIri := ⟨"urn:mentor", rfl⟩
private def r : WfIri := ⟨"urn:other", rfl⟩
private def x : Subject := .bnode "x"
private def y : Subject := .bnode "y"
private def edge (i : WfIri) : Triple := ⟨x, owlInverseOf, .iri i⟩
private def maps : Assignments where
  CE _ := none
  DR _ := none
  OPE s := if s = .iri p then some (.prop p) else if s = .iri q then some (.prop q) else none
  DPE _ := none
  AP _ := none

private def after : Assignments :=
  { maps with OPE := fun s => if s = x then some (.inverse p) else maps.OPE s }

#guard !noExpressions maps [edge p]
#guard !noExpressions maps [edge q, edge p, edge p]
#guard noExpressions maps [edge r]
#guard noExpressions after [edge q]
#guard noExpressions maps [⟨x, owlInverseOf, y.toTerm⟩]
#guard noExpressions maps [⟨.iri p, owlInverseOf, .iri q⟩]
#guard noExpressions maps [typeTriple (.iri p) owlClass, typeTriple (.iri q) rdfsDatatype]
#guard !noExpressions maps [typeTriple x owlClass]
#guard !noExpressions maps [typeTriple x owlRestriction]
#guard !noExpressions maps [typeTriple x rdfsDatatype]
#guard !noExpressions maps [typeTriple x owlDataRange]
#guard noExpressions maps [typeTriple x owlNegativePropertyAssertion]

/-- The same triple would be consumed by Table 11 with a fresh
subject. Once x is bound, that triple can be a Table 16 axiom. -/
theorem enabled : ¬ Expressions.Exhausted maps (.ofList [edge q]) := by
  intro done
  have inv : InverseRule maps "x" (.inverse q) {edge q} := .inverse (y := q) rfl rfl
  exact done _ _ (.inverse inv) (fun _ e => List.mem_cons.mpr (.inl e))

theorem bound :
    Expressions.Exhausted after (.ofList [edge q]) ∧
      Axioms.Binary after ⟨edge q, .inverseObjectProperties [] (.inverse p) (.prop q)⟩ :=
  ⟨noExpressions_sound rfl, .inverseObjectProperties (x := x) (y := .iri q) rfl rfl⟩

private def main : Triple := ⟨x, owlSameAs, .iri p⟩
private def note : Annotation := .mk [] rdfsComment (.iri r)
private def empty : ANN.Rows := ⟨[], []⟩
private def marked : ANN.Rows := ⟨[], [(x,note)]⟩
private def different := typeTriple x owlAllDifferent
private def reified := main :: frameList owlAxiom "a" main

-- Even an empty ANN on a Table 17 frame takes priority over plain axioms.
#guard !quiet empty reified
#guard !quiet marked (reified.reverse ++ reified)
#guard !quiet empty [typeTriple x owlAxiom]
#guard quiet empty [typeTriple (.iri q) owlAxiom]
#guard quiet marked [main]
#guard quiet empty [different]
#guard quiet marked [typeTriple y owlAllDifferent]
#guard !quiet marked [different]
#guard !quiet marked [typeTriple x owlAllDisjointClasses]
#guard !quiet marked [typeTriple x owlAllDisjointProperties]
#guard !quiet marked [typeTriple x owlNegativePropertyAssertion]
#guard quiet marked [main, main, typeTriple y owlNegativePropertyAssertion]

/-- An annotation assertion on x does not annotate every axiom
mentioning x. A pending direct carrier with subject y has empty ANN. -/
theorem plain_next :
    Axioms.Next maps marked.den.ann (.ofList [main, typeTriple y owlAllDifferent])
      ⟨⟨main, .sameIndividual [] [.anon "x", .named p]⟩, ∅, none⟩ := by
  refine ⟨⟨.inl ⟨.sameIndividual x (.iri p), rfl⟩, ?_, ?_⟩,
    .inr (quiet_sound (s := marked) rfl maps)⟩
  · exact .inr ⟨quiet_no_frame (s := marked) rfl main, rfl⟩
  · rintro _ (rfl | h | h)
    · exact List.mem_cons_self
    · exact False.elim h
    · exact False.elim h

#print axioms enabled
#print axioms bound
#print axioms plain_next

end L4Factoidal.OWL.Mapping.Match.PriorityTests
