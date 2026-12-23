/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5, Tables 5.4
and 5.9. https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Table 5.4 characterises pairs of existing class resources. Existence
of a complement for every class is an additional assumption in the
informative Table 8.2. The following model uses the normative tables
on the input graphs themselves, without the transformations in §7.
-/
import L4Factoidal.OWL.RdfBased.DisjointComplementCheck

namespace L4Factoidal.OWL.RdfBased.DisjointComplementCheck
open L4Factoidal.RDF Spec2004 RL Model.Expanded
open SharedRestrictionCheck (resourceOnly graph2004 compatible_resource project_resource)
open JointDatatypes (rdf)

section Extension
variable {M : Family} (lit : WfLiteral → U M)

private def selected (x : U M) : Prop := x = cls 13 ∨ x = cls 14

private theorem denoted {f : Rename.Change} {u : WfIri} (h : anchor f u = true) :
    selected (M := M) (name (Rename.target f u)) := by
  rcases of_decide_eq_true h with eq | eq
  · rw [eq]
    exact .inl rfl
  · rw [eq]
    exact .inr rfl

/-- Check both rows and both columns against every point. Projection
covers the whole expanded domain, including fresh datatype resources,
values, facet properties and negative assertion witnesses. -/
private theorem missing (k : Model.Kind) (sel : k = 13 ∨ k = 14) (x : U M) :
    ¬ (model M lit).iext (prop 10) (cls k) x ∧
    ¬ (model M lit).iext (prop 10) x (cls k) := by
  have absent : ∀ i : Model.Point,
      ¬ Model.Rel (Model.lo 10) (Model.cc k) i ∧
      ¬ Model.Rel (Model.lo 10) i (Model.cc k) := by
    rcases sel with rfl | rfl <;> unfold Model.Rel <;> decide +kernel
  rw [prop_edge,prop_edge,ordinary (by decide),ordinary (by decide)]
  exact absent (tag x)

/-- Neither class has an incoming or outgoing complement edge. This
is a property of this interpretation, not a law about disjointness. -/
theorem no_edge {x y : U M} (sel : (x = cls 13 ∨ x = cls 14) ∨ (y = cls 13 ∨ y = cls 14)) :
    ¬ (model M lit).iext ((model M lit).iIri owlComplementOf) x y := by
  rcases sel with (rfl | rfl) | (rfl | rfl)
  · exact (missing lit 13 (.inl rfl) y).1
  · exact (missing lit 14 (.inr rfl) y).1
  · exact (missing lit 13 (.inl rfl) x).2
  · exact (missing lit 14 (.inr rfl) x).2

theorem refutes {f : Rename.Change} {t : Triple} (bad : blocked f t = true)
    (a : BnodeAssignment (U M)) : ¬ TripleHolds (Rename.rename (model M lit) f) a t := by
  obtain ⟨s,p,b⟩ := t
  simp only [blocked,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at bad
  obtain ⟨rfl,h⟩ := bad
  apply no_edge lit (x := denotSubject (Rename.rename (model M lit) f) a s)
    (y := denotTerm (Rename.rename (model M lit) f) a b)
  rcases h with hs | hb
  · cases s with
    | iri => exact .inl (denoted hs)
    | bnode => contradiction
  · cases b with
    | iri => exact .inr (denoted hb)
    | bnode | literal | tripleTerm => contradiction

end Extension

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {xs ys : List Triple}

/-- The countermodel covers the conclusion vocabulary. Its failure
to satisfy the conclusion is entirely due to a false triple for every
assignment of the conclusion's own blank nodes. -/
theorem countermodel_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true)
    (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (goal : (graph2004 ys hy).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs ys = true) :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p e,
      Rdf2004.Satisfies (rdf o iri tag r) multiple v l p e (graph2004 xs hx) ∧
      v.Covers (graph2004 ys hy) ∧ ¬ Spec2004.Satisfies v l (graph2004 ys hy) := by
  have verified := verified ok
  simp only [DisjointModelCheck.check,Bool.and_eq_true] at verified
  obtain ⟨⟨_,absent⟩,checked⟩ := verified
  obtain ⟨p,base⟩ := Model.Expanded.interpretation o pair iri tag r accept
    (fun _ => Model.Expanded.nil) (fun _ => False) (fun _ h => h.elim) multiple
  have rest := DisjointModelCheck.holds base.tables (AliasUniversal.resource hx) checked
  obtain ⟨q,sat⟩ := AliasReduction.witness (plan := DisjointModelCheck.plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well absent
    (AliasUniversal.restore _ _ _ rest)
  refine ⟨_,_,_,q,_,sat,AliasSearch.covered _ _ hy goal,?_⟩
  intro holds
  have sol := ((sat.1.rdf.toRdfs.toRdf.satisfies_project
    (compatible_resource hy _)).mp holds).2
  rw [project_resource] at sol
  obtain ⟨a,truth⟩ := sol
  obtain ⟨t,mem,bad⟩ := obstruction ok
  exact refutes (M := family o pair) (fun _ => Model.Expanded.nil) bad a (truth t mem)

theorem nonentailment (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    ¬ Rdf2004.Entails (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  have valid := AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
    (fun _ h => .inr h) hx (names ok).1
  have goal := AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
    (fun _ h => .inr h) hy (names ok).2
  obtain ⟨v,i,l,p,e,⟨model,sat⟩,_,no⟩ :=
    countermodel_valid (multiple := multiple) pair AliasJoint.vocabulary hx hy valid goal ok
  intro ent
  exact no (ent v i l p e model (by rintro _ rfl; exact sat) _ rfl)

#print axioms no_edge
#print axioms refutes
#print axioms countermodel_valid
#print axioms nonentailment
end L4Factoidal.OWL.RdfBased.DisjointComplementCheck
