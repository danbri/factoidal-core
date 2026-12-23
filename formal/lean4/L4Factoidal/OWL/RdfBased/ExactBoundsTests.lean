/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4, 5.6, 8.1 and 8.4.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The missing witnesses in these controls are absent from the
interpretation. A missing statement alone gives no such evidence.
-/
import L4Factoidal.OWL.RdfBased.ExactBounds
import L4Factoidal.OWL.RdfBased.MinimumLaws
import L4Factoidal.OWL.DirectExactBounds
import L4Factoidal.OWL.ProfileMinimum
import L4Factoidal.OWL.ProfileMaximum

namespace L4Factoidal.OWL.RdfBased.ExactBoundsTests
open L4Factoidal.RDF Spec2004 RL Comprehension ExactBounds RestrictionTables

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
    {V : Vocabulary} {i : RDF.Interp} {l : Assignment i} {p : Parameters i}
    {e : A → i.idom} {c r : WfIri} {t : Typed} {m : Mode}

/-- WebOnt-cardinality-001 and 003. Even a lower-bound resource
does not fill in for a missing upper-bound assertion. -/
theorem upper_needed
    (sat : Rdf2004.Satisfies D multiple V l p e (graph .direct .exact c r t))
    (absent : ¬ ∃ a, Node i (i.iIri r) (l.typed t) .maximum a) :
    ¬ Rdf2004.Entails D multiple
      (· = graph .direct .exact c r t) (· = graph .direct .pair c r t) := by
  intro ent
  obtain ⟨a,b,pair,_⟩ := entails_iff.mp ent V i l p e sat
  exact absent ⟨a,pair.1⟩

/-- WebOnt-cardinality-002. A resource with an exact count suffices
for direct subclass edges without any list assumption. -/
theorem exact_suffices
    (sat : Rdf2004.Satisfies D multiple V l p e (graph .direct .pair c r t))
    (node : ∃ a, Node i (i.iIri r) (l.typed t) .exactly a) :
    Spec2004.Satisfies V l (graph .direct .exact c r t) := by
  obtain ⟨a,marked⟩ := node
  exact (target_iff sat.1 sat.2).mpr ⟨a,a,marked,fun h => (h rfl).elim⟩

/-- WebOnt-cardinality-004 and 006. A resource with an exact count
must appear in a singleton reading for the same property and value. -/
theorem singleton_needed (inter : m ≠ .direct)
    (sat : Rdf2004.Satisfies D multiple V l p e (graph m .pair c r t))
    (absent : ∀ a, Node i (i.iIri r) (l.typed t) .exactly a →
      ¬ ∃ s, i.iext (i.iIri rdfFirst) s a ∧ i.iext (i.iIri rdfRest) s (i.iIri rdfNil)) :
    ¬ Rdf2004.Entails D multiple (· = graph m .pair c r t) (· = graph m .exact c r t) := by
  intro ent
  obtain ⟨a,b,one,head⟩ := entails_iff.mp ent V i l p e sat
  obtain ⟨s,read⟩ := head inter
  exact absent a one ⟨s,singleton_edges read⟩

/-- The singleton reading reuses the named class from the premise.
Only the exact row of 8.4 and sequence existence are needed here. -/
theorem named_exact_row
    (sat : Rdf2004.Satisfies D multiple V l p e (graph .named .pair c r t))
    (row : CardinalityRow i p.numbers .exactly) (seq : Sequences i) :
    Spec2004.Satisfies V l (graph .named .exact c r t) :=
  target_with_rows sat.1 sat.2 row (fun _ => seq)

/-- In the direct form neither lists nor the other restriction rows
are assumed. This is conditional on unqualified cardinality existence. -/
theorem direct_with_cardinalities :
    EntailsWith (· = .unqualifiedCardinalities) D multiple
      (· = graph .direct .exact c r t) (· = graph .direct .pair c r t) :=
  with_cardinalities rfl (fun h => (h rfl).elim)

/-- The older whole-table hypothesis is inconsistent. Compare
`named_exact_row` for an implication using just the rows in question. -/
theorem named_with_sequences :
    EntailsWith (fun k => k = .restrictions ∨ k = .sequences) D multiple
      (· = graph .named .pair c r t) (· = graph .named .exact c r t) :=
  with_comprehension (.inl rfl) (fun _ => .inr rfl)

/-- Blank labels for minimum and maximum can denote the same
resource. If they do, every source has exactly n successors. -/
theorem coincident_bounds {q a : i.idom} {n : Nat} (h : SemanticTables i p)
    (nodes : Nodes i q (p.numbers.value n) .pair a a) (x : i.idom) :
    Bound.exactly.holds n (i.iext q x) := by
  have low := h.restrictions.cardinality .minimum a n q nodes.2.1 nodes.2.2 x
  have high := h.restrictions.cardinality .maximum a n q nodes.1.1 nodes.1.2 x
  have atMost : ¬ Direct.AtLeast (n + 1) (i.iext q x) :=
    fun many => high.mp (low.mpr (many.weaken (Nat.le_succ n) (fun _ h => h))) many
  exact ⟨low.mp (high.mpr atMost),atMost⟩

/-- WebOnt-equivalentClass-005. Every model with a universal role
satisfies the proposed equivalence. Such a premise model cannot
also serve as the required countermodel. -/
theorem universal_agreement {d : WfIri} {n : Nat}
    (left : Rdf2004.Satisfies D multiple V l p e (graph .direct .exact c r t))
    (right : Spec2004.Satisfies V l (graph .direct .exact d r t))
    (value : p.numbers.value n = l.typed t)
    (all : ∀ x y, i.iext (i.iIri r) x y) :
    Spec2004.Satisfies V l (comparison c d) := by
  apply (comparison_iff left.1 left.2 right value).mpr
  intro x exactCount
  exact (exactCount.2 (MinimumLaws.universal p.numbers all x (n+1))).elim

#print axioms universal_agreement
#print axioms upper_needed
#print axioms exact_suffices
#print axioms singleton_needed
#print axioms named_exact_row
#print axioms direct_with_cardinalities
#print axioms named_with_sequences
#print axioms coincident_bounds

end L4Factoidal.OWL.RdfBased.ExactBoundsTests

namespace L4Factoidal.OWL.Profiles.ExactBoundsTests
open L4Factoidal.RDF Struct DS

/-- In RL an allowed upper bound at zero can have exactly the same
meaning as the excluded exact-count term. The expansion into both
bounds is also excluded. No profile decision depends on evaluation. -/
theorem zero_object {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data) (p : ObjPropExpr) (q : Option ClassExpr)
    (prop : RL.OPE p) (qual : RL.MaxFiller q) :
    I.expr (.exactCard 0 p q) = I.expr (.maxCard 0 p q) ∧
    RL.Super (.maxCard 0 p q) ∧ Excluded (.exactCard 0 p q) ∧
    Excluded (.intersection [.maxCard 0 p q,.minCard 0 p q]) :=
  ⟨DS.ExactBounds.zero I (.object p q), (Maximum.object_super_iff ..).mpr ⟨by decide,prop,qual⟩,
   Exact.object_excluded .., (Minimum.object_excluded 0 p q).intersection (by simp)⟩

theorem zero_data {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data) (p : WfIri) (q : Option DataRange)
    (prop : RL.DP p) (qual : RL.OptionalRange q) :
    I.expr (.dataExactCard 0 p q) = I.expr (.dataMaxCard 0 p q) ∧
    RL.Super (.dataMaxCard 0 p q) ∧ Excluded (.dataExactCard 0 p q) ∧
    Excluded (.intersection [.dataMaxCard 0 p q,.dataMinCard 0 p q]) :=
  ⟨DS.ExactBounds.zero I (.data p q), (Maximum.data_super_iff ..).mpr ⟨by decide,prop,qual⟩,
   Exact.data_excluded .., (Minimum.data_excluded 0 p q).intersection (by simp)⟩

#print axioms zero_object
#print axioms zero_data
end L4Factoidal.OWL.Profiles.ExactBoundsTests
