/-
OWL 2 RDF-Based Semantics (Second Edition), Tables 5.5, 5.8 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The range assertion bounds the objects of all property pairs. The
self edges are separate hypotheses. All claims concern denotations
in a given interpretation, with no comprehension or unique names.
-/
import L4Factoidal.OWL.RdfBased.NominalLaws

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF RL NominalLaws

variable {i : RDF.Interp} {q c u v : i.idom} {es : List i.idom} {p : Parameters i}

namespace NominalLaws.OnRange

/-- Tables 5.8 and 5.13. Inverse functionality gives exactly the
diagonal on the enumerated range, including when the range is empty.
The property need not be reflexive on the entire resource domain. -/
theorem diagonal_iff (r : OnRange i q es) (h : PropertyTables i) :
    icext i q (i.iIri owlInverseFunctionalProperty) ↔
      ∀ x y, i.iext q x y ↔ x = y ∧ y ∈ es := by
  constructor
  · intro inv x y
    exact ⟨fun xy => ⟨r.diagonal h inv x y xy,r.bounded x y xy⟩,
      fun ⟨eq,hy⟩ => eq.symm ▸ r.loops y hy⟩
  · intro diag
    apply (h.inverseFunctional q).mpr
    exact ⟨r.typed,fun x y z xz yz =>
      ((diag x z).mp xz).1.trans ((diag y z).mp yz).1.symm⟩

theorem functional (r : OnRange i q es) (h : PropertyTables i)
    (inv : icext i q (i.iIri owlInverseFunctionalProperty)) :
    icext i q (i.iIri owlFunctionalProperty) := by
  apply (h.functional q).mpr
  exact ⟨r.typed,fun x y z xy xz =>
    (r.diagonal h inv x y xy).symm.trans (r.diagonal h inv x z xz)⟩

theorem transitive_of_inverseFunctional (r : OnRange i q es) (h : PropertyTables i)
    (inv : icext i q (i.iIri owlInverseFunctionalProperty)) :
    icext i q (i.iIri owlTransitiveProperty) := by
  apply (h.transitive q).mpr
  exact ⟨r.typed,fun x y z xy yz => (r.diagonal h inv x y xy).symm ▸ yz⟩

/-- With two positions a symmetric property is either the diagonal or
the full square on the range. The edge from the first entry to the
second suffices to distinguish the cases when the entries differ. -/
theorem pair_extension (r : OnRange i q [u,v]) (h : PropertyTables i)
    (sym : icext i q (i.iIri owlSymmetricProperty)) (x y : i.idom) :
    i.iext q x y ↔ x ∈ [u,v] ∧ y ∈ [u,v] ∧ (x = y ∨ i.iext q u v) := by
  have back := ((h.symmetric q).mp sym).2
  constructor
  · intro xy
    have yx := back x y xy
    have hx := r.bounded y x yx
    have hy := r.bounded x y xy
    refine ⟨hx,hy,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact .inl rfl | exact .inr xy | exact .inr yx
  · rintro ⟨hx,hy,eq | uv⟩
    · exact eq.symm ▸ r.loops y hy
    have xx := r.loops x hx
    have vu := back u v uv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption

end NominalLaws.OnRange

namespace OneOfLaws.Enumeration

/-- Any number of enumeration positions is allowed. Repetitions give
the same property pairs. No additional range or domain class is needed. -/
theorem range_diagonal (e : Enumeration i c es) (h : SemanticTables i p)
    (rng : i.iext (i.iIri rdfsRange) q c) (loops : ∀ x ∈ es, i.iext q x x)
    (inv : icext i q (i.iIri owlInverseFunctionalProperty)) :
    (∀ x y, i.iext q x y ↔ x = y ∧ y ∈ es) ∧
    icext i q (i.iIri owlSymmetricProperty) ∧
    icext i q (i.iIri owlTransitiveProperty) ∧
    icext i q (i.iIri owlFunctionalProperty) := by
  have r := on_range h e rng loops
  exact ⟨(r.diagonal_iff h.properties).mp inv,r.symmetric h.properties inv,
    r.transitive_of_inverseFunctional h.properties inv,r.functional h.properties inv⟩

/-- Symmetry and the two self edges suffice for transitivity here.
The two entries can denote the same resource. This inference does
not extend to symmetric paths through three distinct resources. -/
theorem range_symmetric_pair (e : Enumeration i c [u,v]) (h : SemanticTables i p)
    (rng : i.iext (i.iIri rdfsRange) q c) (loops : ∀ x ∈ [u,v], i.iext q x x)
    (sym : icext i q (i.iIri owlSymmetricProperty)) :
    icext i q (i.iIri owlTransitiveProperty) ∧
    ∀ x y, i.iext q x y ↔ x ∈ [u,v] ∧ y ∈ [u,v] ∧ (x = y ∨ i.iext q u v) := by
  have r := on_range h e rng loops
  exact ⟨r.transitive h.properties sym,r.pair_extension h.properties sym⟩

end OneOfLaws.Enumeration

#print axioms OnRange.diagonal_iff
#print axioms OnRange.functional
#print axioms OnRange.transitive_of_inverseFunctional
#print axioms OnRange.pair_extension
#print axioms OneOfLaws.Enumeration.range_diagonal
#print axioms OneOfLaws.Enumeration.range_symmetric_pair
end L4Factoidal.OWL.RdfBased
