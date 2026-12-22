/-
Controls for Concepts §6.3 and RDF Semantics §0.3 (10 February 2004).
-/
import L4Factoidal.RDF.Spec2004Merge
import L4Factoidal.RDF.Spec2004Tests

namespace L4Factoidal.RDF.Spec2004.MergeTests
open Graph2004

private def p : WfIri := ⟨"urn:p",rfl⟩
private def edge (x y : BNodeId) : Statement := ⟨.bnode x,p,.bnode y⟩
private def link (x y : BNodeId) := singleton (edge x y)

/-- A constant map can be a bijection on occurring blank nodes. -/
theorem loop_iso (x y : BNodeId) : (link x x).Iso (link y y) := by
  have inv : ∀ b, (link x x).Uses b → (fun _ => x) ((fun _ => y) b) = b := by
    rintro b ⟨t,ht,occurs⟩
    have eq : t = edge x x := ht
    subst t
    simpa [Statement.Uses,edge] using occurs
  have iso := iso_rename (g := link x x) (r := fun _ => x) (f := fun _ => y) inv
  have img : (link x x).rename (fun _ => y) = link y y := by
    apply Graph2004.ext
    intro t
    constructor
    · rintro ⟨s,hs,rfl⟩
      have eq : s = edge x x := hs
      subst s
      rfl
    · intro ht
      exact ⟨edge x x,rfl,Eq.symm (show t = edge y y from ht)⟩
  exact img ▸ iso

/-- Collapsing two distinct blank nodes into one is a proper instance. -/
theorem no_collapse (x y z : BNodeId) (diff : x ≠ y) :
    ¬ (link x y).Iso (link z z) := by
  rintro ⟨f,r,e,_⟩
  have eq : (edge x y).rename f = edge z z := e.maps _ rfl
  have sx : f x = z := Subject.bnode.inj (congrArg Statement.s eq)
  have sy : f y = z := Object.bnode.inj (congrArg Statement.o eq)
  have left := e.inverse x ⟨edge x y,rfl,.inl rfl⟩
  have right := e.inverse y ⟨edge x y,rfl,.inr rfl⟩
  rw [sx] at left
  rw [sy] at right
  exact diff (left.symm.trans right)

example (x y : BNodeId) (diff : x ≠ y) :
    ((link x x).merge (link y y)).Iso ((link x x).union (link y y)) := by
  apply (merge_spec _ _).iso
  apply Apart.union_merge
  rintro b ⟨s,hs,sb⟩ ⟨t,ht,tb⟩
  have es : s = edge x x := hs
  have et : t = edge y y := ht
  subst s t
  simp only [Statement.Uses,edge, Subject.bnode.injEq, Object.bnode.injEq,or_self] at sb tb
  exact diff (sb.trans tb.symm)

/-- The two-element model from the scope controls witnesses a strict
difference between merging two graphs and identifying their labels. -/
theorem merge_without_union :
    ∃ (i : Interp) (v : Vocabulary) (l : Assignment i) (g h : Graph2004),
      Satisfies v l (g.merge h) ∧ ¬ Satisfies v l (g.union h) ∧
      ¬ g.IsMerge h (g.union h) := by
  obtain ⟨a,b,bad⟩ := ModelTests.shared_label "shared"
  exact ⟨_,_,_,_,_,satisfies_merge.mpr ⟨a,b⟩,bad,
    fun m => bad (m.satisfies.mpr ⟨a,b⟩)⟩

#print axioms loop_iso
#print axioms no_collapse
#print axioms merge_without_union

end L4Factoidal.RDF.Spec2004.MergeTests
