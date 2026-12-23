/-
Limits of this particular model for OWL 2 RDF-Based Semantics
Table 5.3. Renaming resources cannot supply arbitrary witnesses
for cardinality predicates. This is no restriction on the
interpretations admitted by the specification.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Domain
import L4Factoidal.OWL.RdfBased.Model.Expanded.Interpretation

namespace L4Factoidal.OWL.RdfBased.Model.Expanded

variable {M : Family}

/-- Every nonempty property has a value outside each fresh datatype. -/
theorem empty_of_fresh_range {p : Property} {t : RDF.WfIri}
    (h : ∀ x y : U M, rel p x y → typ y (.dt t)) : ∀ x y : U M, ¬ rel p x y := by
  have hit := (range_iff p _ ((member_ic _).mpr (.inr ⟨t,rfl⟩))).mpr h
  rw [ordinary (by decide), tag_property] at hit
  have e : index p = 24 := (range_41 _).mp hit
  intro x y hxy
  have u := rel_upper hxy
  rw [e] at u
  exact empty_upper _ _ u

open L4Factoidal.RDF RL
variable (lit : WfLiteral → U M) (denote : WfIri → U M)
private abbrev renamed : RDF.Interp := { model M lit with iIri := denote }
local notation "J" => renamed lit denote

/-- Preserve the type relation and the specified range. The other
names may be reassigned arbitrarily. -/
theorem noFreshProperty {u p c t f : WfIri}
    (same : denote RDFS.rdfType = prop 0) (target : denote t = .dt f)
    (row : VocabularyTables.Property J u p c t) (x y : U M) :
    ¬ (J).iext (denote u) x y := by
  rintro ⟨q,eq,w⟩
  refine empty_of_fresh_range (p := q) (t := f) ?_ x y w
  intro a b hab
  have e := (row.2 a b ⟨q,eq,hab⟩).2
  change relation (denote RDFS.rdfType) b (denote t) at e
  rw [same,target] at e
  exact (icext_iff lit _ _).mp e

/-- With a fresh interpretation of xsd:nonNegativeInteger, neither
maximum predicate can have an instance in any such renaming. -/
theorem noMaximum {f : WfIri}
    (same : denote RDFS.rdfType = prop 0) (target : denote xsdNonNegativeInteger = .dt f)
    (v : VocabularyTables.Properties J) (x y : U M) :
    ¬ (J).iext (denote owlMaxCardinality) x y ∧
    ¬ (J).iext (denote owlMaxQualifiedCardinality) x y :=
  ⟨noFreshProperty lit denote same target v.maxCardinality x y,
   noFreshProperty lit denote same target v.maxQualifiedCardinality x y⟩

#print axioms empty_of_fresh_range
#print axioms noFreshProperty
#print axioms noMaximum
end L4Factoidal.OWL.RdfBased.Model.Expanded
