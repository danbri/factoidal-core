/-
RDF 1.2 Semantics §§4–5 and 7–9, Candidate Recommendation Draft,
10 December 2026.
https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/

A union uses one assignment for every occurrence of a shared blank
node. A merge takes copies with disjoint blank nodes. The same
interpretation must satisfy both copies. The graph operations do not
assume a finite set of triples or a bound on triple-term nesting.
-/
import L4Factoidal.RDF.GraphMerge
import L4Factoidal.RDF.RenamingSemantics

namespace L4Factoidal.RDF.Spec12

variable {i : Model} {a c : Assignment i} {g h m : GraphDen}

/-- Locality.
Says: the value of a subject depends only on its own blank node, if any.
Does not say: every IRI denotes a resource in a simple interpretation. -/
theorem subject_agree {s : Subject} (same : ∀ b ∈ subjectBnodes s, a b = c b) :
    subject i a s = subject i c s := by
  cases s with
  | iri => rfl
  | bnode b => rw [subject,subject,same b List.mem_cons_self]

/-- Locality.
Says: agreement on all occurrences preserves the complete partial
denotation, including failure of IL or IT at any depth.
Does not say: occurrence of a triple term asserts its inner triple. -/
theorem value_agree {t : Term} (same : ∀ b ∈ termBnodes t, a b = c b) :
    value i a t = value i c t := by
  induction t with
  | iri | literal => rfl
  | bnode b => rw [value,value,same b List.mem_cons_self]
  | tripleTerm s p o ih =>
    have hs := subject_agree (i := i) (s := s) (a := a) (c := c)
      (fun b hb => same b (List.mem_append_left _ hb))
    have ho := ih (fun b hb => same b (List.mem_append_right _ hb))
    simp only [value,hs,ho]

/-- Locality.
Says: changing the assignment outside the triple preserves its truth.
Does not say: different occurrences of a blank node can be assigned independently. -/
theorem Holds.agree {t : Triple} (same : ∀ b ∈ tripleBnodes t, a b = c b) :
    Holds i a t ↔ Holds i c t := by
  have hs := subject_agree (i := i) (s := t.s) (a := a) (c := c)
    (fun b hb => same b (List.mem_append_left _ hb))
  have ho := value_agree (i := i) (t := t.o) (a := a) (c := c)
    (fun b hb => same b (List.mem_append_right _ hb))
  simp only [Holds,hs,ho]

/-- Union criterion.
Says: witnesses for the two parts can be combined exactly when
they can be chosen to agree on the shared blank nodes.
Does not say: any two witnessing assignments will agree there. -/
theorem Satisfies.union_iff_agree :
    Satisfies i (g ∪ h) ↔ ∃ a c : Assignment i,
      (∀ t ∈ g, Holds i a t) ∧ (∀ t ∈ h, Holds i c t) ∧
      ∀ b, g.Mentions b → h.Mentions b → a b = c b := by
  classical
  constructor
  · rintro ⟨f,all⟩
    exact ⟨f,f,fun t ht => all t (.inl ht),fun t ht => all t (.inr ht),fun _ _ _ => rfl⟩
  · rintro ⟨f,k,left,right,same⟩
    let both : Assignment i := fun b => if g.Mentions b then f b else k b
    refine ⟨both,fun t ht => ?_⟩
    rcases (GraphDen.mem_union t g h).mp ht with hg | hh
    · refine (Holds.agree (i := i) (a := f) (c := both) (t := t) ?_).mp (left t hg)
      intro b hb
      have used : g.Mentions b := ⟨t,hg,hb⟩
      simp only [both,if_pos used]
    · refine (Holds.agree (i := i) (a := k) (c := both) (t := t) ?_).mp (right t hh)
      intro b hb
      by_cases used : g.Mentions b
      · simp only [both,if_pos used,same b used ⟨t,hh,hb⟩]
      · simp only [both,if_neg used]

/-- Satisfaction.
Says: disjoint blank-node scopes allow separate witnesses in one model.
Does not say: disjointness of IRI vocabularies is necessary. -/
theorem Satisfies.union_of_apart (i : Model) (apart : g.Apart h) :
    Satisfies i (g ∪ h) ↔ Satisfies i g ∧ Satisfies i h := by
  rw [Satisfies.union_iff_agree]
  constructor
  · rintro ⟨f,k,left,right,_⟩
    exact ⟨⟨f,left⟩,⟨k,right⟩⟩
  · rintro ⟨⟨f,left⟩,⟨k,right⟩⟩
    exact ⟨f,k,left,right,fun b hg hh => (apart b hg hh).elim⟩

/-- Merge lemma.
Says: every merge has exactly the common models of its inputs.
Does not say: the original graphs' blank nodes have disjoint scopes. -/
theorem Satisfies.merge_iff (i : Model) (merge : g.IsMerge h m) :
    Satisfies i m ↔ Satisfies i g ∧ Satisfies i h := by
  obtain ⟨_,_,left,right,apart,rfl⟩ := merge
  exact (Satisfies.union_of_apart i apart).trans
    (and_congr (Satisfies.rename_iff i left).symm (Satisfies.rename_iff i right).symm)

/-- Simple entailment.
Says: a merge represents two separately scoped premises.
Does not say: either premise alone entails the conclusion. -/
theorem Entails.merge_iff (merge : g.IsMerge h m) (e : GraphDen) :
    Entails m e ↔ ∀ i, Satisfies i g → Satisfies i h → Satisfies i e :=
  ⟨fun ent i hg hh => ent i ((Satisfies.merge_iff i merge).mpr ⟨hg,hh⟩),
    fun ent i hm => ((Satisfies.merge_iff i merge).mp hm).elim (ent i)⟩

/-- Simple entailment.
Says: entailment of a merge is equivalent to entailment of both graphs.
Does not say: the same applies to a union sharing blank nodes. -/
theorem Entails.merge_goal_iff (merge : g.IsMerge h m) (e : GraphDen) :
    Entails e m ↔ Entails e g ∧ Entails e h := by
  constructor
  · intro ent
    exact ⟨fun i he => ((Satisfies.merge_iff i merge).mp (ent i he)).1,
      fun i he => ((Satisfies.merge_iff i merge).mp (ent i he)).2⟩
  · rintro ⟨left,right⟩ i he
    exact (Satisfies.merge_iff i merge).mpr ⟨left i he,right i he⟩

variable {D : DatatypeMap}

/-- Entailment for a fixed datatype map.
Says: separate premise witnesses suffice under the same conditions,
including the RDF or RDFS interpretation conditions.
Does not say: the graphs can use different datatype maps. -/
theorem EntailsUnder.merge_iff (cond : DModel D → Prop) (merge : g.IsMerge h m) (e : GraphDen) :
    EntailsUnder D cond m e ↔ ∀ i, cond i →
      Satisfies i.toModel g → Satisfies i.toModel h → Satisfies i.toModel e :=
  ⟨fun ent i ok hg hh => ent i ok ((Satisfies.merge_iff i.toModel merge).mpr ⟨hg,hh⟩),
    fun ent i ok hm => ((Satisfies.merge_iff i.toModel merge).mp hm).elim (ent i ok)⟩

/-- Entailment for a fixed datatype map.
Says: the two independently scoped conclusions can be checked separately
under the same conditions, including RDF and RDFS.
Does not say: the chosen conditions admit a premise model. -/
theorem EntailsUnder.merge_goal_iff (cond : DModel D → Prop) (merge : g.IsMerge h m) (e : GraphDen) :
    EntailsUnder D cond e m ↔ EntailsUnder D cond e g ∧ EntailsUnder D cond e h := by
  constructor
  · intro ent
    exact ⟨fun i ok he => ((Satisfies.merge_iff i.toModel merge).mp (ent i ok he)).1,
      fun i ok he => ((Satisfies.merge_iff i.toModel merge).mp (ent i ok he)).2⟩
  · rintro ⟨left,right⟩ i ok he
    exact (Satisfies.merge_iff i.toModel merge).mpr ⟨left i ok he,right i ok he⟩

#print axioms subject_agree
#print axioms value_agree
#print axioms Holds.agree
#print axioms Satisfies.union_iff_agree
#print axioms Satisfies.union_of_apart
#print axioms Satisfies.merge_iff
#print axioms Entails.merge_iff
#print axioms Entails.merge_goal_iff
#print axioms EntailsUnder.merge_iff
#print axioms EntailsUnder.merge_goal_iff
end L4Factoidal.RDF.Spec12
