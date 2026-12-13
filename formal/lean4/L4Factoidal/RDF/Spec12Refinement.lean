/-
The decisions of the finite simple-entailment procedure, including
nested triple terms, against the dated RDF 1.2 interpretation. RDF 1.1
agreement is restricted to its own syntax.
-/
import L4Factoidal.RDF.Spec12Interpolation
import L4Factoidal.RDF.GraphRefinement
import L4Factoidal.RDF.Edition

namespace L4Factoidal.RDF.Spec12

theorem simpleEntails_iff (xs ys : Graph) :
    simpleEntails xs ys = true ↔ Entails (.ofList xs) (.ofList ys) :=
  (simpleEntails_iff_instance xs ys).trans interpolation.symm

/-- A datatype list cannot change a simple-entailment answer. Manifest
tests asking for recognition are dispatched separately to D-entailment. -/
theorem regime_simple (D : List WfIri) (xs ys : Graph) :
    regimeEntails .simple D xs ys = simpleEntails xs ys := rfl

theorem edition12_simple (D : List WfIri) (xs ys : Graph) :
    Edition.entails? .v12 .simple D xs ys = some true ↔ Entails (.ofList xs) (.ofList ys) := by
  rw [Edition.entails12, regime_simple, Option.some.injEq]
  exact simpleEntails_iff xs ys

/-- The two simple entailment relations agree on the RDF 1.1 fragment,
including graph sets that need not have a finite enumeration. -/
theorem agrees11 (g h : Spec11.Graph11) :
    Entails g.val h.val ↔ GraphDen.SimpleEntailsMt g.val h.val :=
  interpolation.trans (GraphDen.interpolationLemma (Spec11.ttFree g) (Spec11.ttFree h))

theorem edition11_simple (D : List WfIri) {xs ys : Graph}
    (hx : xs.isRdf11 = true) (hy : ys.isRdf11 = true) :
    Edition.entails? .v11 .simple D xs ys = some true ↔
      GraphDen.SimpleEntailsMt (.ofList xs) (.ofList ys) := by
  have ok := (Edition.admitted11 .simple D xs ys).mpr ⟨hx, hy⟩
  unfold Edition.entails? at ok ⊢
  split
  · rw [Option.some.injEq]
    exact simpleEntails_iff_models hx hy
  · rename_i reject
    rw [if_neg reject] at ok
    contradiction

#print axioms simpleEntails_iff
#print axioms edition12_simple
#print axioms edition11_simple
#print axioms agrees11

namespace Examples

private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def a : WfIri := ⟨"urn:a", rfl⟩
private def b : WfIri := ⟨"urn:b", rfl⟩

private def quoted : Graph := [⟨.iri a, p, .tripleTerm (.iri b) q (.iri a)⟩]
private def inner : Graph := [⟨.iri b, q, .iri a⟩]

/-- §5.3. Mentioning a triple does not assert it. The inner proposition
is defined in the separating interpretation and absent from its facts. -/
theorem quoted_not_asserted :
    ¬ Entails (.ofList quoted) (.ofList inner) := by
  rw [← simpleEntails_iff]
  decide

private def nested (s : Subject) (o : Term) : Graph :=
  [⟨s, p, .tripleTerm (.iri b) q (.tripleTerm s p o)⟩]

-- One label across three positions, including the innermost object.
private def shared : Graph := nested (.bnode "x") (.bnode "x")
#guard simpleEntails (nested (.iri a) (.iri a)) shared
#guard !simpleEntails (nested (.iri a) (.iri b)) shared

theorem shared_at_every_depth :
    Entails (.ofList (nested (.iri a) (.iri a))) (.ofList shared) ∧
    ¬ Entails (.ofList (nested (.iri a) (.iri b))) (.ofList shared) := by
  simp only [← simpleEntails_iff]
  decide

private def number (s : String) : Graph :=
  [⟨.iri a, p, .literal ⟨⟨s, xsdInteger, none, none⟩, rfl⟩⟩]

#guard !regimeEntails .simple [xsdInteger] (number "042") (number "42")
#guard regimeEntails .d [xsdInteger] (number "042") (number "42")

#print axioms quoted_not_asserted
#print axioms shared_at_every_depth

end Examples
end L4Factoidal.RDF.Spec12
