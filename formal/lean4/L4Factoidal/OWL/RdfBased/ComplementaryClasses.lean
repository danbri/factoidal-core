/-
OWL 2 RDF-Based Semantics (Second Edition), Tables 5.4, 5.9 and 5.10.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Disjointness of a pair tests both positions, even when they denote
the same resource. Complementary classes always satisfy this test.
No list or complement resource is constructed by these laws.
-/
import L4Factoidal.OWL.RdfBased.RelationTables
import L4Factoidal.OWL.RdfBased.BooleanTables

namespace L4Factoidal.OWL.RdfBased.RelationTables
open L4Factoidal.RDF RL

/-- Tables 5.9–5.10, semantic equivalence.
Says: the positional test for two classes is exactly binary disjointness.
Does not say: the two positions must denote distinct classes. -/
theorem disjoint_pair_iff (i : RDF.Interp) (a b : i.idom) :
    DisjointClasses i [a,b] ↔
      icext i a (i.iIri RDFS.rdfsClass) ∧ icext i b (i.iIri RDFS.rdfsClass) ∧
      ∀ x, icext i x a → icext i x b → False := by
  constructor
  · rintro ⟨typed,apart⟩
    exact ⟨typed a (by simp),typed b (by simp),apart ⟨0,by simp⟩ ⟨1,by simp⟩
      (fun e => Nat.zero_ne_one (congrArg Fin.val e))⟩
  · rintro ⟨ha,hb,apart⟩
    refine ⟨by simp [ha,hb],?_⟩
    intro j k ne x
    have positions : ∀ j k : Fin 2, j ≠ k →
        (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) := by decide +kernel
    rcases positions j k ne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact apart x
    · exact fun h₂ h₁ => apart x h₁ h₂

variable {i : RDF.Interp} {a b : i.idom}

/-- Tables 5.9–5.10, sufficient condition.
Says: any two classes without a common instance pass the pair test.
Does not say: their union covers the domain. -/
theorem disjoint_pair (ha : icext i a (i.iIri RDFS.rdfsClass))
    (hb : icext i b (i.iIri RDFS.rdfsClass))
    (apart : ∀ x, icext i x a → icext i x b → False) : DisjointClasses i [a,b] :=
  (disjoint_pair_iff i a b).mpr ⟨ha,hb,apart⟩

/-- Tables 5.9–5.10, agreement of two semantic conditions.
Says: the test on a pair agrees with the corresponding disjointWith edge.
Does not say: the interpretation must contain a sequence head for the pair. -/
theorem pair_iff_disjointWith (h : RelationTables i) :
    DisjointClasses i [a,b] ↔ i.iext (i.iIri owlDisjointWith) a b :=
  (disjoint_pair_iff i a b).trans (h.disjointWith a b).symm

/-- Tables 5.4 and 5.10, semantic consequence.
Says: an existing complement edge implies positional disjointness.
Does not say: every class has a complement in the domain. -/
theorem complementary_pair (h : BooleanTables i)
    (edge : i.iext (i.iIri owlComplementOf) a b) : DisjointClasses i [a,b] := by
  obtain ⟨ha,hb,eq⟩ := (h.complementOf a b).mp edge
  exact disjoint_pair ha hb (fun x hx => (eq x).mp hx)

#print axioms disjoint_pair_iff
#print axioms disjoint_pair
#print axioms pair_iff_disjointWith
#print axioms complementary_pair
end L4Factoidal.OWL.RdfBased.RelationTables
