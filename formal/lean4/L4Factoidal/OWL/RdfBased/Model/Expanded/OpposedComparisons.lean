/-
OWL 2 RDF-Based Semantics (2012), §5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The restriction relations gain pairs shared with class inclusion,
class disjointness and complement. Their targets also meet at the
empty property. The following checks verify Tables 5.8, 5.9 and 5.12
on all resources, including data values and negative assertions.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedMasks
import L4Factoidal.OWL.RdfBased.Model.Expanded.Characteristics
import L4Factoidal.OWL.RdfBased.Model.Expanded.Domain

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
variable {M : Family} (n : Numbers M)

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- Finite certificate.
Says: each comparison mask fits in 69 rows of 69 bits.
Does not say: the resource domain is finite. -/
theorem fit (p : Pred) : fixedPart p >>> area = 0 := by
  revert p
  decide +kernel

/-- Finite certificate.
Says: the sample detects failed comparisons, while upper and lower
bounds ensure inclusions and disjointness survive expansion.
Does not say: every resource has a unique representative in the sample. -/
private theorem check (p q : Pred) (h : varied p ∨ varied q) :
    (Rel (lo 3) (pp p) (pp q) ↔ below (fixedPart p) (fixedPart q) = true) ∧
    (p ≠ q → Rel (lo 3) (pp p) (pp q) → below (high p) (low q) = true) ∧
    (Rel disjointMask (pp p) (pp q) ↔ apart (fixedPart p) (fixedPart q) = true) ∧
    (Rel disjointMask (pp p) (pp q) → apart (high p) (high q) = true) ∧
    (Rel (lo 9) (pp p) (pp q) ↔ p = 7 ∧ q = 7) := by
  unfold Rel
  revert p q
  decide +kernel

/-- Index invariant.
Says: the shared index of data facets lies outside the changed rows.
Does not say: no data property changes. -/
private theorem notData {p : Pred} (h : varied p) : p ≠ 14 := by
  rintro rfl
  exact (by decide : ¬ varied 14) h

/-- Index invariant.
Says: equality of indices identifies the property in a modified row.
Does not say: distinct facet properties have distinct indices. -/
private theorem diagonal {p q : Property} (h : varied (index p) ∨ varied (index q))
    (e : index p = index q) : p = q := by
  rw [← e,or_self] at h
  have miss := notData h
  cases p <;> cases q <;> simp only [index,Sum.inl.injEq] at e miss ⊢ <;> first
    | exact e
    | exact (miss rfl).elim
    | exact (miss e).elim

/-- Interpretation invariant.
Says: an edge of a proper subproperty of the universal data property
avoids every excluded facet source, so the edge belongs to every facet.
Does not say: the universal data property is included in a facet. -/
private theorem intoData {p q : Property} (ne : index p ≠ index q)
    (hit : Rel (lo 3) (pp (index p)) (pp (index q))) (eq : index q = 14)
    {x y : U M} (edge : extension n (property p) x y) : extension n (property q) x y := by
  have cert : ∀ (i : Pred), i ≠ 14 → Rel (lo 3) (pp i) (pp 14) →
      below (high i) (lo 14) = true ∧ ∀ j : Point, ¬ Rel (high i) 14 j := by
    unfold Rel
    decide +kernel
  rw [eq] at hit ne
  obtain ⟨sub,excluded⟩ := cert _ ne hit
  have bound := upper n edge
  have data : Rel (lo 14) (tag x) (tag y) := below_at sub _ bound
  rw [outside n (fun h => notData h eq)]
  cases q with
  | inl k =>
    change k = 14 at eq
    subst k
    exact (ordinary (p := 14) (by decide) _ _).mpr data
  | inr f =>
    refine ⟨?_,(data_iff _ _).mp data⟩
    rintro rfl
    exact excluded _ bound

/-- Table 5.8, interpretation witness.
Says: the existing subproperty assertions are exact for the new extensions.
Does not say: subproperty assertions determine the individual edges. -/
theorem inclusion (p q : Property) : edge (M := M) 3 (property p) (property q) ↔
    ∀ x y : U M, extension n (property p) x y → extension n (property q) x y := by
  by_cases d : varied (index p) ∨ varied (index q)
  · have test := check _ _ d
    rw [subP_edge,subP,tag_property,tag_property]
    constructor
    · rintro ⟨hit,_⟩ x y h
      by_cases eq : index p = index q
      · rwa [← diagonal d eq]
      by_cases facet : index q = 14
      · exact intoData n eq hit facet h
      exact lower n facet (below_at (test.2.1 eq hit) _ (upper n h))
    · intro inc
      refine ⟨test.1.mpr ((below_rel (fit _)).mpr ?_),?_⟩
      · intro x y h
        exact (on_sample n q x y).mp (inc _ _ ((on_sample n p x y).mpr h))
      · intro a b
        exact (d.elim (fun h => notData h (pp_injective (q := 14) a))
          (fun h => notData h (pp_injective (q := 14) b))).elim
  · simp only [not_or] at d
    simp only [outside n d.1,outside n d.2,sub_prop]

/-- Table 5.9, interpretation witness.
Says: property equivalence here means inclusion in both directions.
Does not say: equivalent property names must be identical. -/
theorem equality (p q : Property) : edge (M := M) 5 (property p) (property q) ↔
    ∀ x y : U M, extension n (property p) x y ↔ extension n (property q) x y := by
  rw [eq_prop]
  constructor
  · intro h x y
    exact ⟨(inclusion n p q).mp ((sub_prop ..).mpr fun a b => (h a b).mp) x y,
      (inclusion n q p).mp ((sub_prop ..).mpr fun a b => (h a b).mpr) x y⟩
  · intro h x y
    exact ⟨(sub_prop p q).mp ((inclusion n ..).mpr fun a b => (h a b).mp) x y,
      (sub_prop q p).mp ((inclusion n ..).mpr fun a b => (h a b).mpr) x y⟩

/-- Table 5.9, interpretation witness.
Says: the disjointness assertions coincide with absence of a common pair.
Does not say: disjoint properties have disjoint domains. -/
theorem disjoint (p q : Property) : extension n (prop 7) (property p) (property q) ↔
    ∀ x y : U M, extension n (property p) x y → extension n (property q) x y → False := by
  by_cases d : varied (index p) ∨ varied (index q)
  · have test := (check _ _ d).2.2
    change Rel disjointMask (tag _) (tag _) ↔ _
    rw [tag_property,tag_property]
    constructor
    · exact fun hit _ _ h k => apart_at (test.2.1 hit) _ (upper n h) (upper n k)
    · intro dis
      exact test.1.mpr ((apart_rel (fit _)).mpr fun x y h k =>
        dis _ _ ((on_sample n p x y).mpr h) ((on_sample n q x y).mpr k))
  · simp only [not_or] at d
    have same : ∀ i j : Pred, ¬ varied i → ¬ varied j →
        (Rel disjointMask (pp i) (pp j) ↔ Rel (lo 7) (pp i) (pp j)) := by
      unfold Rel
      decide +kernel
    change Rel disjointMask (tag _) (tag _) ↔ _
    rw [tag_property,tag_property,same _ _ d.1 d.2,← tag_property,← tag_property,
      ← ordinary (M := M) (p := 7) (by decide)]
    simp only [outside n d.1,outside n d.2,disjoint_prop]

/-- Model invariant.
Says: the property disjointness table is symmetric.
Does not say: every pair of distinct properties is disjoint. -/
theorem symmetric (i j : Point) :
    Rel disjointMask i j ↔ Rel disjointMask j i := by
  revert i j
  unfold Rel
  decide +kernel

/-- These twelve pairs distinguish the modified relations from
every converse except the symmetric disjointness relation. -/
private theorem unique_inverse (p q : Property) (d : varied (index p))
    (inv : ∀ x y : U M, extension n (property p) x y ↔ extension n (property q) y x) :
    index p = 7 ∧ index q = 7 := by
  have cert : ∀ i j : Pred, varied i →
      let eq := fun x y => Rel (fixedPart i) x y ↔ Rel (fixedPart j) y x
      eq 55 29 → eq 25 25 → eq 56 24 → eq 30 29 → eq 29 24 → eq 30 46 →
      eq 25 50 → eq 29 46 → eq 17 55 → eq 32 32 → eq 26 31 → eq 39 24 →
      i = 7 ∧ j = 7 := by
    unfold Rel
    decide +kernel
  have atPair (x y : Point) := (on_sample n p x y).symm.trans
    ((inv _ _).trans (on_sample n q y x))
  exact cert _ _ d (atPair ..) (atPair ..) (atPair ..) (atPair ..) (atPair ..) (atPair ..)
    (atPair ..) (atPair ..) (atPair ..) (atPair ..) (atPair ..) (atPair ..)

/-- Table 5.12, interpretation witness.
Says: inverse properties in this interpretation have the stated converse relations.
Does not say: a name must exist for every converse. -/
theorem inverse (p q : Property) : edge (M := M) 9 (property p) (property q) ↔
    ∀ x y : U M, extension n (property p) x y ↔ extension n (property q) y x := by
  by_cases d : varied (index p) ∨ varied (index q)
  · rw [ordinary (by decide),tag_property,tag_property,(check _ _ d).2.2.2.2]
    constructor
    · rintro ⟨hp,hq⟩ x y
      rw [extension,tag_property,hp,extension,tag_property,hq]
      exact symmetric _ _
    · intro inv
      exact d.elim (fun h => unique_inverse n p q h inv)
        (fun h => (unique_inverse n q p h (fun x y => (inv y x).symm)).symm)
  · simp only [not_or] at d
    simp only [outside n d.1,outside n d.2,inverse_prop]

#print axioms fit
#print axioms symmetric
#print axioms inclusion
#print axioms equality
#print axioms disjoint
#print axioms inverse

end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
