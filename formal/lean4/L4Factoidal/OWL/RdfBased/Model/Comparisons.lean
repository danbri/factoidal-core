/-
Extensional comparisons for an infinite model of OWL 2 RDF-Based
Semantics, Tables 5.4, 5.8 and 5.9. The converse directions inspect
the embedded representatives. The forward directions bound arbitrary
edges, including those contributed by negative assertion witnesses.
-/
import L4Factoidal.OWL.RdfBased.Model.Projection

namespace L4Factoidal.OWL.RdfBased.Model

theorem sub_class (c d : Kind) :
    edge 4 (cls c) (cls d) ↔ ∀ x, member c x → member d x := by
  rw [ordinary (by decide)]
  change bit (lower 4) (cc c) (cc d) = true ↔ _
  rw [subc,below_mem (fits_ext c)]
  exact ⟨fun h x => h (point x),fun h x => by simpa only [member_embed] using h (embed x)⟩

theorem eq_class (c d : Kind) :
    edge 6 (cls c) (cls d) ↔ ∀ x, member c x ↔ member d x := by
  rw [ordinary (by decide)]
  change bit (lower 6) (cc c) (cc d) = true ↔ _
  rw [eqc,Bool.and_eq_true,← show edge 4 (cls c) (cls d) ↔ bit (lower 4) (cc c) (cc d) = true from
    ordinary (by decide) _ _,← show edge 4 (cls d) (cls c) ↔ bit (lower 4) (cc d) (cc c) = true from
    ordinary (by decide) _ _,sub_class,sub_class]
  exact ⟨fun ⟨h,k⟩ x => ⟨h x,k x⟩,fun h => ⟨fun x => (h x).mp,fun x => (h x).mpr⟩⟩

theorem disjoint_class (c d : Kind) :
    edge 8 (cls c) (cls d) ↔ ∀ x, member c x → member d x → False := by
  rw [ordinary (by decide)]
  change bit (lower 8) (cc c) (cc d) = true ↔ _
  rw [disC,apart_mem (fits_ext c)]
  exact ⟨fun h x => h (point x),fun h x => by simpa only [member_embed] using h (embed x)⟩

theorem complement (c d : Kind) :
    edge 10 (cls c) (cls d) ↔ ∀ x, member c x ↔ ¬ member d x := by
  rw [ordinary (by decide)]
  change bit (lower 10) (cc c) (cc d) = true ↔ _
  rw [complements,Bool.and_eq_true,apart_mem (fits_ext c),
    below_mem (by decide +kernel : 0xffffffffffffffff >>> 64 = 0)]
  have all : ∀ x : Point, Mem 0xffffffffffffffff x := by unfold Mem; decide +kernel
  constructor
  · rintro ⟨sep,cov⟩ x
    refine ⟨sep (point x),fun h => ?_⟩
    have u := cov (point x) (all _)
    simp only [Mem,Nat.testBit_or,Bool.or_eq_true] at u
    exact u.resolve_right h
  · intro h
    have he (x : Point) : Mem (ext c) x ↔ ¬ Mem (ext d) x := by
      simpa only [member_embed] using h (embed x)
    refine ⟨fun x => (he x).mp,fun x _ => ?_⟩
    simp only [Mem,Nat.testBit_or,Bool.or_eq_true]
    by_cases yes : Mem (ext d) x
    · exact .inr yes
    · exact .inl ((he x).mpr yes)

theorem sub_prop (p q : Pred) :
    edge 3 (prop p) (prop q) ↔ ∀ x y, edge p x y → edge q x y := by
  rw [ordinary (by decide),point_prop,point_prop]
  change bit (lower 3) (pp p) (pp q) = true ↔ _
  constructor
  · intro hit x y h
    by_cases eq : p = q
    · exact eq ▸ h
    obtain ⟨f,b,s,_,_⟩ := project_three x y y
    exact (bounds b s q).1 (below_at ((subp p q).2 eq hit) _ ((bounds b s p).2 h))
  · intro inc
    rw [(subp p q).1,below_rel (fits p)]
    exact fun x y => by simpa only [sample] using inc (embed x) (embed y)

theorem eq_prop (p q : Pred) :
    edge 5 (prop p) (prop q) ↔ ∀ x y, edge p x y ↔ edge q x y := by
  rw [ordinary (by decide),point_prop,point_prop]
  change bit (lower 5) (pp p) (pp q) = true ↔ _
  rw [eqp,Bool.and_eq_true,← show edge 3 (prop p) (prop q) ↔ bit (lower 3) (pp p) (pp q) = true from
    by rw [ordinary (by decide),point_prop,point_prop]; rfl,← show edge 3 (prop q) (prop p) ↔ bit (lower 3) (pp q) (pp p) = true from
    by rw [ordinary (by decide),point_prop,point_prop]; rfl,sub_prop,sub_prop]
  exact ⟨fun ⟨h,k⟩ x y => ⟨h x y,k x y⟩,
    fun h => ⟨fun x y => (h x y).mp,fun x y => (h x y).mpr⟩⟩

theorem disjoint_prop (p q : Pred) :
    edge 7 (prop p) (prop q) ↔ ∀ x y, edge p x y → edge q x y → False := by
  rw [ordinary (by decide),point_prop,point_prop]
  change bit (lower 7) (pp p) (pp q) = true ↔ _
  constructor
  · intro hit x y h k
    obtain ⟨f,b,s,_,_⟩ := project_three x y y
    exact apart_at ((disP p q).2 hit) _ ((bounds b s p).2 h) ((bounds b s q).2 k)
  · intro sep
    rw [(disP p q).1,apart_rel (fits p)]
    exact fun x y => by simpa only [sample] using sep (embed x) (embed y)

theorem domain_iff (p : Pred) (c : Kind) :
    edge 1 (prop p) (cls c) ↔ ∀ x y, edge p x y → member c x := by
  rw [ordinary (by decide),point_prop]
  change bit (lower 1) (pp p) (cc c) = true ↔ _
  constructor
  · intro hit x y h
    obtain ⟨f,b,s,_,_⟩ := project_three x y y
    exact (member_project b c x).mpr ((rows_iff c (f x) (f y)).mp
      (below_at ((domain p c).2 hit) _ ((bounds b s p).2 h)))
  · intro inc
    rw [(domain p c).1,below_rel (fits p)]
    intro x y l
    exact (rows_iff c x y).mpr ((member_embed c x).mp (inc _ _ ((sample p x y).mpr l)))

theorem range_iff (p : Pred) (c : Kind) :
    edge 2 (prop p) (cls c) ↔ ∀ x y, edge p x y → member c y := by
  rw [ordinary (by decide),point_prop]
  change bit (lower 2) (pp p) (cc c) = true ↔ _
  constructor
  · intro hit x y h
    obtain ⟨f,b,s,_,_⟩ := project_three x y y
    exact (member_project b c y).mpr ((cols_iff c (f x) (f y)).mp
      (below_at ((rangeOf p c).2 hit) _ ((bounds b s p).2 h)))
  · intro inc
    rw [(rangeOf p c).1,below_rel (fits p)]
    intro x y l
    exact (cols_iff c x y).mpr ((member_embed c y).mp (inc _ _ ((sample p x y).mpr l)))

#print axioms complement
#print axioms sub_prop
#print axioms domain_iff
#print axioms disjoint_prop
end L4Factoidal.OWL.RdfBased.Model
