/-
A sufficient test for incompatible consistency and positive entailment
expectations with a resource-only premise. Both inputs present sets. No assumption about the correctness of the catalogue is used.
-/
import L4Factoidal.OWL.RdfBased.FirstOmission
import L4Factoidal.OWL.RdfBased.SharedRestrictionTransfer

namespace L4Factoidal.OWL.RdfBased.FirstOmission
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck

def absent (t : Triple) : Bool :=
  decide (t.s ≠ .iri rdfFirst ∧ t.p ≠ rdfFirst ∧ t.o ≠ .iri rdfFirst)

def check (xs ys : List Triple) : Bool :=
  xs.all absent && ys.any fun t => decide (t.p = rdfFirst)

theorem check_congr {xs xs' ys ys' : List Triple}
    (premise : ∀ t, t ∈ xs ↔ t ∈ xs') (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check xs ys = check xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,premise,goal]

/-- The conclusion can contain literals. Every RDF 2004 graph with
the given projection has the required predicate, even if a literal
has more than one possible preimage. -/
theorem conflict_project {xs ys : List Triple} {h : Graph2004} {pg : h.Projectable}
    (hx : resourceOnly xs = true) (proj : h.project pg = .ofList ys) (ok : check xs ys = true)
    {A : Type} {D : Rdf2004.Specification A} (free : Available D) (multiple : Bool) :
    ¬ (Rdf2004.Consistent D multiple (· = graph2004 xs hx) ∧
       Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = h)) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨avoids,⟨s,q,o⟩,mem,eq⟩ := ok
  apply incompatible free
  · rintro ⟨⟨s,q,o⟩,⟨proj,hit⟩,use⟩
    obtain ⟨hs,hp,ho⟩ := of_decide_eq_true (avoids _ hit)
    rcases use with a | b | c
    · exact hs a
    · exact hp b
    · change o = .iri rdfFirst at c
      subst o
      exact ho rfl
  · rintro t ⟨⟨_,_,_⟩,⟨_,hit⟩,rfl⟩
    have := List.all_eq_true.mp hx _ hit
    contradiction
  · have member : (Triple.mk s q o) ∈ h.project pg := by rw [proj]; exact mem
    obtain ⟨t,hit,reading⟩ := Graph2004.mem_project_iff.mp member
    exact ⟨t,hit,(congrArg Triple.p reading).trans eq⟩

theorem conflict {xs ys : List Triple} (hx : resourceOnly xs = true)
    (hy : resourceOnly ys = true) (ok : check xs ys = true)
    {A : Type} {D : Rdf2004.Specification A} (free : Available D) (multiple : Bool) :
    ¬ (Rdf2004.Consistent D multiple (· = graph2004 xs hx) ∧
       Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy)) :=
  conflict_project hx (project_resource hy) ok free multiple

#print axioms check_congr
#print axioms conflict_project
#print axioms conflict
end L4Factoidal.OWL.RdfBased.FirstOmission
