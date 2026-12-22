/-
A sufficient check for a graph consequence of the RDF-Based tables.
It receives finite presentations of the two graphs. It does not read
catalogue metadata, labels, or an OWL structural ontology.
-/
import L4Factoidal.OWL.RdfBased.SharedRestriction

namespace L4Factoidal.OWL.RdfBased.SharedRestrictionCheck
open L4Factoidal.RDF RL

private def evidence (xs : List Triple) (p q : WfIri) (r : Triple) : Bool :=
  decide (r.p = owlHasValue ∧
    (⟨.iri p,rdfType,.iri owlFunctionalProperty⟩ : Triple) ∈ xs ∧
    (⟨.iri q,rdfType,.iri owlFunctionalProperty⟩ : Triple) ∈ xs ∧
    (⟨.iri p,rdfsDomain,r.s.toTerm⟩ : Triple) ∈ xs ∧
    (⟨.iri q,rdfsDomain,r.s.toTerm⟩ : Triple) ∈ xs ∧
    (⟨r.s,owlOnProperty,.iri p⟩ : Triple) ∈ xs ∧
    (⟨r.s,owlOnProperty,.iri q⟩ : Triple) ∈ xs)

private def supported (xs : List Triple) : Triple → Bool
  | ⟨.iri p,rel,.iri q⟩ => decide (rel = owlEquivalentProperty) && xs.any (evidence xs p q)
  | _ => false

def check (xs ys : List Triple) : Bool := ys.all (supported xs)

/-- The endpoints of each accepted conclusion are IRIs from the
premise. Only the predicate might need a new vocabulary entry. -/
theorem conclusion_shape {xs ys : List Triple} (h : check xs ys = true) {t : Triple}
    (mem : t ∈ ys) : ∃ p q : WfIri,
    t = ⟨.iri p,owlEquivalentProperty,.iri q⟩ ∧
    (⟨.iri p,rdfType,.iri owlFunctionalProperty⟩ : Triple) ∈ xs ∧
    (⟨.iri q,rdfType,.iri owlFunctionalProperty⟩ : Triple) ∈ xs := by
  have ok := List.all_eq_true.mp h t mem
  unfold supported at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, evidence] at ok
  obtain ⟨rfl,_,_,_,fp,fq,_⟩ := ok
  exact ⟨_,_,rfl,fp,fq⟩

theorem check_congr {xs xs' ys ys' : List Triple}
    (premise : ∀ t, t ∈ xs ↔ t ∈ xs') (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check xs ys = check xs' ys' := by
  have same : supported xs = supported xs' := by
    funext t
    apply Bool.eq_iff_iff.mpr
    unfold supported
    split <;> simp only [Bool.and_eq_true, List.any_eq_true, evidence, decide_eq_true_eq, premise]
  apply Bool.eq_iff_iff.mpr
  simp only [check, same, List.all_eq_true, goal]

theorem sound {xs ys : List Triple} (h : check xs ys = true) :
    GraphDen.EntailsUnder SharedRestrictionConditions (.ofList xs) (.ofList ys) := by
  intro i rules model
  refine ⟨fun _ => i.idomWit, ?_⟩
  intro t ht
  have ok := List.all_eq_true.mp h t ht
  unfold supported at ok
  split at ok <;> try contradiction
  rename_i p rel q
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ok
  obtain ⟨eq,⟨⟨d,r,v⟩,mem,proof⟩⟩ := ok
  subst rel
  simp only [evidence, decide_eq_true_eq] at proof
  obtain ⟨rfl,fp,fq,dp,dq,op,oq⟩ := proof
  obtain ⟨a,all⟩ := sharedRestriction_entails (g := .ofList xs)
    (p := p) (q := q) (d := d) (v := v) fp fq dp dq op oq mem i rules model
  -- All conclusions are ground. Their truth is independent of the
  -- choice of assignment, even when different restrictions were used.
  exact all _ ((GraphDen.mem_singleton _ _).mpr rfl)

#print axioms check_congr
#print axioms sound
end L4Factoidal.OWL.RdfBased.SharedRestrictionCheck
