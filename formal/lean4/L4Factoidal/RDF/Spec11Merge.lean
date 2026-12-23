/-
RDF 1.1 Semantics §§4, 5, 7–9.
https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/

A merge preserves the RDF 1.1 term restrictions. Satisfaction also
requires defined literal values under the selected datatype map.
-/
import L4Factoidal.RDF.GraphMerge
import L4Factoidal.RDF.RenamingSemantics

namespace L4Factoidal.RDF.Spec11

variable {D : DatatypeMap} {g h k m : Graph11}

private theorem terms {j : GraphDen} (r : g.val.IsRenaming j) :
    ∀ t ∈ j, Term11 t.o := by
  obtain ⟨f,_,rfl⟩ := r
  rintro _ ⟨t,ht,rfl⟩
  have ok := g.property t ht
  change Term11 (GraphDen.renameTerm f t.o)
  cases e : t.o <;> rw [e] at ok <;> exact ok

/-- Closure.
Says: every merge of RDF 1.1 graphs again meets the RDF 1.1 term
restrictions, including the absence of directional literals.
Does not say: a literal is well typed under every datatype map. -/
theorem merge_terms {j : GraphDen} (merge : g.val.IsMerge h.val j) :
    ∀ t ∈ j, Term11 t.o := by
  obtain ⟨_,_,left,right,_,rfl⟩ := merge
  exact fun t mem => Or.elim mem (terms left t) (terms right t)

/-- Existence.
Says: there is an RDF 1.1 graph merging these inputs.
Does not say: its spelling is unique. -/
theorem exists_merge (g h : Graph11) : ∃ m : Graph11, g.val.IsMerge h.val m.val := by
  obtain ⟨j,merge⟩ := GraphDen.exists_merge g.val h.val
  exact ⟨⟨j,merge_terms merge⟩,merge⟩

/-- Truth in one interpretation.
Says: all assignments and literal conditions correspond in both
directions, at the same D and the same interpretation.
Does not say: the interpreted literals must be defined. -/
theorem TrueIn.merge_iff (i : DModel D) (merge : g.val.IsMerge h.val m.val) :
    TrueIn i m ↔ TrueIn i g ∧ TrueIn i h := by
  obtain ⟨j,k,a,b,apart,eq⟩ := merge
  let left : Graph11 := ⟨j,terms a⟩
  let right : Graph11 := ⟨k,terms b⟩
  rw [TrueIn.rename_iff (g := g) (h := left) i a,
      TrueIn.rename_iff (g := h) (h := right) i b,
      TrueIn.iff_defined, TrueIn.iff_defined, TrueIn.iff_defined, ← eq,
      apart.satisfies_union]
  constructor
  · rintro ⟨⟨hg,hh⟩,valid⟩
    exact ⟨⟨hg,fun t ht => valid t (.inl ht)⟩,⟨hh,fun t ht => valid t (.inr ht)⟩⟩
  · rintro ⟨⟨hg,vg⟩,⟨hh,vh⟩⟩
    exact ⟨⟨hg,hh⟩,fun t ht => Or.elim ht (vg t) (vh t)⟩

/-- Multiple premises.
Says: a merge represents the two separate premises under arbitrary
fixed conditions on D-interpretations, including RDF and RDFS.
Does not say: independent interpretation choices can be combined. -/
theorem Entails.merge_iff (conditions : DModel D → Prop) (merge : g.val.IsMerge h.val m.val) :
    Entails D conditions m k ↔
      ∀ i, conditions i → TrueIn i g → TrueIn i h → TrueIn i k :=
  ⟨fun ent i ok left right => ent i ok ((TrueIn.merge_iff i merge).mpr ⟨left,right⟩),
   fun ent i ok sat => ((TrueIn.merge_iff i merge).mp sat).elim (ent i ok)⟩

/-- Multiple conclusions.
Says: separate entailments are equivalent to entailment of a merge.
Does not say: two conclusions with the same label have a common witness
for that label. -/
theorem Entails.merge_goal_iff (conditions : DModel D → Prop) (merge : g.val.IsMerge h.val m.val) :
    Entails D conditions k m ↔ Entails D conditions k g ∧ Entails D conditions k h :=
  ⟨fun ent =>
    ⟨fun i ok sat => ((TrueIn.merge_iff i merge).mp (ent i ok sat)).1,
     fun i ok sat => ((TrueIn.merge_iff i merge).mp (ent i ok sat)).2⟩,
   fun pair i ok sat => (TrueIn.merge_iff i merge).mpr ⟨pair.1 i ok sat,pair.2 i ok sat⟩⟩

#print axioms merge_terms
#print axioms exists_merge
#print axioms TrueIn.merge_iff
#print axioms Entails.merge_iff
#print axioms Entails.merge_goal_iff
end L4Factoidal.RDF.Spec11
