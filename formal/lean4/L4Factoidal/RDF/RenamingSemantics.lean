/-
RDF 1.1 Semantics §§5–9 and RDF 1.2 Semantics §§5–9 (10 December 2026).
https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/
https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/

An isomorphic scoping graph has the same truth conditions. Keep the
two interpretation types separate. Recognition and undefined literal
values in 1.1, and partial denotation of nested triple terms in 1.2,
must be preserved even under an arbitrary fixed datatype map.
-/
import L4Factoidal.RDF.GraphRenaming
import L4Factoidal.RDF.Spec11
import L4Factoidal.RDF.Spec12Regimes

namespace L4Factoidal.RDF
namespace Spec11
variable {D : DatatypeMap} {g h k l : Graph11}

/-- Decomposition.
Says: the common reduct accounts for the graph assignment, while the
datatype map determines whether every object is defined.
Does not say: the reduct alone enforces datatype recognition. -/
theorem TrueIn.iff_defined (i : DModel D) (g : Graph11) :
    TrueIn i g ↔ GraphDen.Satisfies i.toInterp g.val ∧ ∀ t ∈ g.val, Defined D t.o := by
  constructor
  · rintro ⟨a,p⟩
    exact ⟨⟨a,fun t ht => (p t ht).2⟩,fun t ht => (p t ht).1⟩
  · rintro ⟨⟨a,p⟩,defn⟩
    exact ⟨a,fun t ht => ⟨defn t ht,p t ht⟩⟩

private theorem defined_image (r : g.val.IsRenaming h.val)
    (ok : ∀ t ∈ g.val, Defined D t.o) : ∀ t ∈ h.val, Defined D t.o := by
  obtain ⟨f,_,eq⟩ := r
  rw [← eq]
  rintro _ ⟨t,ht,rfl⟩
  have src := ok t ht
  change Defined D (GraphDen.renameTerm f t.o)
  cases e : t.o <;> rw [e] at src <;> exact src

theorem TrueIn.rename_iff (i : DModel D) (r : g.val.IsRenaming h.val) :
    TrueIn i g ↔ TrueIn i h := by
  rw [TrueIn.iff_defined,TrueIn.iff_defined]
  exact and_congr (r.satisfies_iff i.toInterp) ⟨defined_image r,defined_image r.symm⟩

/-- This includes RDF and RDFS entailment for the same chosen D. -/
theorem Entails.rename_iff (conditions : DModel D → Prop)
    (left : g.val.IsRenaming h.val) (right : k.val.IsRenaming l.val) :
    Entails D conditions g k ↔ Entails D conditions h l := by
  unfold Entails
  exact forall_congr' fun i => forall_congr' fun _ =>
    imp_congr (TrueIn.rename_iff i left) (TrueIn.rename_iff i right)

#print axioms TrueIn.iff_defined
#print axioms TrueIn.rename_iff
#print axioms Entails.rename_iff
end Spec11

namespace Spec12
variable {g h k l : GraphDen}

theorem subject_rename (i : Model) (a : Assignment i) (f : BNodeId → BNodeId)
    (s : Subject) : subject i a (GraphDen.renameSubject f s) = subject i (a ∘ f) s := by
  cases s <;> rfl

theorem value_rename (i : Model) (a : Assignment i) (f : BNodeId → BNodeId)
    (t : Term) : value i a (GraphDen.renameTerm f t) = value i (a ∘ f) t := by
  induction t with
  | tripleTerm s p o ih => simp only [GraphDen.renameTerm,value,subject_rename,ih]
  | _ => rfl

theorem Satisfies.of_rename {i : Model} {f : BNodeId → BNodeId}
    (sat : Satisfies i (g.rename f)) : Satisfies i g := by
  obtain ⟨a,p⟩ := sat
  refine ⟨a ∘ f,fun t ht => ?_⟩
  have ok := p (GraphDen.renameTriple f t) ⟨t,ht,rfl⟩
  simpa only [Holds,GraphDen.renameTriple,subject_rename,value_rename] using ok

theorem Satisfies.rename_iff (i : Model) (r : g.IsRenaming h) :
    Satisfies i g ↔ Satisfies i h := by
  obtain ⟨u,_,hu⟩ := r.symm
  obtain ⟨f,_,hf⟩ := r
  exact ⟨fun s => of_rename (f := u) (hu.symm ▸ s),fun s => of_rename (f := f) (hf.symm ▸ s)⟩

theorem Entails.rename_iff (left : g.IsRenaming h) (right : k.IsRenaming l) :
    Entails g k ↔ Entails h l :=
  forall_congr' fun i => imp_congr (Satisfies.rename_iff i left) (Satisfies.rename_iff i right)

theorem EntailsUnder.rename_iff {D : DatatypeMap} (cond : DModel D → Prop)
    (left : g.IsRenaming h) (right : k.IsRenaming l) :
    EntailsUnder D cond g k ↔ EntailsUnder D cond h l :=
  forall_congr' fun i => forall_congr' fun _ =>
    imp_congr (Satisfies.rename_iff i.toModel left) (Satisfies.rename_iff i.toModel right)

#print axioms value_rename
#print axioms Satisfies.of_rename
#print axioms Satisfies.rename_iff
#print axioms Entails.rename_iff
#print axioms EntailsUnder.rename_iff
end Spec12
end L4Factoidal.RDF
