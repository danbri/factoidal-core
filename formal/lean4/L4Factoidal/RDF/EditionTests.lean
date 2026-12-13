/-
Distinguish RDF 1.1 from RDF 1.2 on graphs valid in both editions.
The RDF negative control includes a countermodel of the dated semantics.
-/
import L4Factoidal.RDF.Edition
import L4Factoidal.RDF.Spec11Examples

namespace L4Factoidal.RDF.Edition.Tests
open L4Factoidal.RDFS Spec11

private def fresh : WfIri := ⟨"urn:only-in-the-goal", rfl⟩
private def resource := [iriTriple fresh rdfType rdfsResource]
#guard entails? .v11 .rdfs [] [] resource == some true
#guard entails? .v12 .rdfs [] [] resource == some true
#guard entails? .v11 .rdf [] [] resource == some false
#guard entails? .v12 .rdf [] [] resource == some false
#guard entails? .v12 .rdfs [] [] [iriTriple fresh rdfType rdfProperty] == some false

private def prop := iriTriple rdfReifies rdfType rdfProperty
private def range := iriTriple rdfReifies rdfsRange rdfsProposition
private def existsProp : Triple := ⟨.bnode "x", rdfType, .iri rdfsProposition⟩
private def dt := iriTriple rdfDirLangString rdfType rdfsDatatype

-- The previous unversioned route was used for *both* editions.
#guard regimeEntails .rdf (withMinimalD [xsdBoolean]) [] [prop]
#guard entails? .v11 .rdf [xsdBoolean] [] [prop] == some false
#guard entails? .v12 .rdf [xsdBoolean] [] [prop] == some true
#guard entails? .v11 .rdfs [] [] [range] == some false
#guard entails? .v12 .rdfs [] [] [range] == some true
#guard entails? .v11 .rdfs [] [] [existsProp] == some false
#guard entails? .v12 .rdfs [] [] [existsProp] == some true
#guard entails? .v11 .rdfs [] [] [dt] == some false
#guard entails? .v12 .rdfs [] [] [dt] == some true

-- Treat the IRI as an ordinary predicate in RDF 1.1. A *use* as a
-- predicate does entail propertyhood. Deleting all such rows would fail.
private def use : Triple := ⟨.iri rdfNil, rdfReifies, .iri rdfList⟩
#guard entails? .v11 .rdf [] [use] [prop] == some true
#guard entails? .v11 .rdfs [] [range] [range] == some true
#guard entails? .v11 .rdfs [] [use] [existsProp] == some false
#guard entails? .v11 .rdfs [] [use, range] [existsProp] == some true
#guard entails? .v11 .rdf [] [] [iriTriple rdf1 rdfType rdfProperty] == some true

-- 1.2 term syntax is refused before consistency and entailment in 1.1.
private def directional : Graph :=
  [⟨.iri rdfNil, rdfValue, .literal (Literal.dirLangString "bonjour" "fr" .ltr)⟩]
private def nested : Graph :=
  [⟨.iri rdfNil, rdfValue, .tripleTerm (.iri rdfNil) rdfType (.iri rdfList)⟩]
#guard entails? .v11 .rdf [] [] directional == none
#guard entails? .v11 .rdf [] nested [] == none
#guard inconsistent? .v11 .rdfs [] directional == none
#guard entails? .v12 .rdf [] directional
  [⟨.iri rdfNil, rdfValue, .bnode "x"⟩, ⟨.bnode "x", rdfType, .iri rdfDirLangString⟩] == some true

namespace Countermodel

open Witness (Resource)

/-- Only rdf:type has a nonempty extension. The resource denoted by
rdf:reifies has no rdf:Property membership. Unconstrained class names
can share a denotation under §8. -/
private def name (d : WfIri) : Resource :=
  if d == xsdString || d == rdfLangString || d == xsdBoolean then .val (.datatype d)
  else if d == rdfType then .type
  else if d == rdfReifies then .constraint
  else .top

private def rel (p x y : Resource) : Prop :=
  p = .type ∧ match y with
  | .top => x ≠ .constraint
  | .val (.datatype d) => ∃ v, InSpace stringsBool d v ∧ Resource.val v = x
  | _ => False

private def model : DModel stringsBool where
  idom := Resource
  idomWit := .top
  iIri := name
  iext := rel
  iTt _ _ _ := .top
  iLit := Witness.model.iLit
  embed := Resource.val
  injective := fun _ _ h => Resource.val.inj h
  identifies := by
    intro d hd _
    rcases hd with rfl | rfl | rfl <;> rfl
  denotes := Witness.model.denotes

private theorem rdf : Rdf model where
  string := .inl rfl
  lang := .inr (.inl rfl)
  property := by
    intro p _ _ hp
    have e : p = Resource.type := hp.1
    rw [e]
    exact ⟨rfl, fun h => nomatch h⟩
  typing := by
    intro d hd x
    rcases hd with rfl | rfl | rfl <;> exact and_iff_right rfl
  properties := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, fun h => nomatch h⟩
  nilList := ⟨rfl, fun h => nomatch h⟩
  container := by
    intro p hp
    have ne : p ≠ rdfReifies := by
      rintro rfl
      obtain ⟨n, hn, _⟩ := hp
      change rdfNamespace ++ "reifies" = rdfNamespace ++ "_" ++ n at hn
      rw [String.append_assoc, String.append_right_inj] at hn
      have he := congrArg String.toList hn
      rw [String.toList_append] at he
      have bad : 'r' = '_' := List.cons.inj he |>.1
      contradiction
    refine ⟨rfl, ?_⟩
    change name p ≠ Resource.constraint
    unfold name
    split
    · exact fun h => nomatch h
    split
    · exact fun h => nomatch h
    split
    · rename_i he
      exact False.elim (ne (eq_of_beq he))
    · exact fun h => nomatch h

/-- RDF 1.1 §8 has a model of the empty graph refuting the RDF 1.2
property axiom, even with xsd:boolean recognised. -/
theorem reifies_not_entailed :
    ¬ Entails stringsBool Rdf (Graph11.ofList [] rfl) (Graph11.ofList [prop] rfl) := by
  intro h
  obtain ⟨a, ha⟩ := h model rdf ⟨fun _ => .top, fun _ ht => nomatch ht⟩
  exact (ha prop List.mem_cons_self).2.2 rfl

#print axioms reifies_not_entailed

end Countermodel
end L4Factoidal.RDF.Edition.Tests
