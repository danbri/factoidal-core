/-
OWL 2 RDF-Based Semantics, Table 5.13, on the infinite model carrier.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Projecting at most three nodes simultaneously preserves distinctions
between those nodes. A positive implication uses the upper bound for
each assumed edge and the lower bound for each required edge. Negative
cases have witnesses among the embedded representatives, where even
absence of an edge is reflected by the lower matrix.
-/
import L4Factoidal.OWL.RdfBased.Model.Projection
import L4Factoidal.OWL.RdfBased.Model.Transpose

namespace L4Factoidal.OWL.RdfBased.Model

/-- Membership of property p in characteristic class c in the sample. -/
def marked (c : Kind) (p : Pred) := (ext c).testBit (pp p).val

/-! ## Finite positive checks -/

/-- Each row of the upper bound contains at most one point. -/
theorem functional_ok (p : Pred) :
    marked 9 p = true → functional (hi p) = true := by
  revert p
  decide +kernel

/-- Each column of the upper bound contains at most one point. -/
theorem inverseFunctional_ok (p : Pred) :
    marked 10 p = true → functional (reversedUpper p.val) = true := by
  revert p
  decide +kernel

/-- Every upper-bound edge has its reverse in the lower bound. -/
theorem symmetric_ok (p : Pred) :
    marked 11 p = true → below (hi p) (reversed p.val) = true := by
  revert p
  decide +kernel

/-- No upper-bound edge has its reverse in the upper bound. -/
theorem asymmetric_ok (p : Pred) :
    marked 12 p = true → apart (hi p) (reversedUpper p.val) = true := by
  revert p
  decide +kernel

/-- The diagonal lies in the lower bound. -/
theorem reflexive_ok (p : Pred) :
    marked 13 p = true → below (lower 11) (lo p) = true := by
  revert p
  decide +kernel

/-- The upper bound misses the diagonal. -/
theorem irreflexive_ok (p : Pred) :
    marked 14 p = true → apart (lower 11) (hi p) = true := by
  revert p
  decide +kernel

/-- Every composite of two upper-bound edges is in the lower bound. -/
theorem transitive_ok (p : Pred) :
    marked 15 p = true → transitiveInto (hi p) (lo p) = true := by
  revert p
  decide +kernel

/-! ## Finite witnesses for failed characteristics

The first index selects a characteristic class and the second a property
in Matrix. The coordinates are in the order of the quantified variables
in Table 5.13. Unused coordinates are zero. These data are checked in
the kernel below. A missing entry defaults to the origin, which is
itself a counterexample for several diagonal conditions.
-/

private def witness : Nat → Nat → Point × Point × Point
  | 9, 34 => (40, 46, 47)
  | 9, 35 => (42, 46, 47)
  | 11, 34 => (40, 46, 0)
  | 11, 35 => (42, 46, 0)
  | 9, 32 => (25,25,26)
  | 11, 32 => (25,26,0)
  | 11, 33 => (33,61,0)
  | 12, 31 => (45,45,0)
  | 12, 32 => (25,25,0)
  | 14, 31 => (45,0,0)
  | 14, 32 => (25,0,0)
  | 15, 32 => (25,26,27)
  | 9, 0 => (0, 26, 29)
  | 9, 1 => (1, 26, 29)
  | 9, 2 => (0, 25, 29)
  | 9, 3 => (0, 0, 13)
  | 9, 4 => (25, 25, 29)
  | 9, 6 => (41, 41, 44)
  | 9, 7 => (0, 3, 5)
  | 9, 8 => (25, 26, 27)
  | 9, 12 => (0, 1, 2)
  | 9, 13 => (0, 0, 1)
  | 9, 14 => (0, 46, 47)
  | 9, 16 => (33, 25, 26)
  | 9, 17 => (45, 46, 47)
  | 9, 18 => (13, 31, 32)
  | 9, 19 => (30, 31, 32)
  | 9, 20 | 9, 21 => (55, 0, 1)
  | 9, 22 => (58, 46, 47)
  | 9, 23 => (56, 0, 1)
  | 9, 27 | 9, 28 => (29, 34, 35)
  | 9, 29 => (30, 45, 40)
  | 9, 30 => (29, 39, 40)
  | 10, 0 => (25, 26, 25)
  | 10, 1 => (4, 6, 25)
  | 10, 2 => (0, 1, 25)
  | 10, 3 => (0, 24, 0)
  | 10, 4 => (25, 28, 25)
  | 10, 6 => (41, 44, 41)
  | 10, 7 => (3, 5, 0)
  | 10, 8 => (26, 27, 25)
  | 10, 12 => (1, 2, 0)
  | 10, 13 => (0, 1, 0)
  | 10, 14 => (0, 1, 46)
  | 10, 18 => (11, 13, 45)
  | 10, 19 => (30, 32, 45)
  | 10, 20 => (55, 56, 0)
  | 10, 21 => (55, 57, 0)
  | 10, 22 => (58, 59, 46)
  | 10, 23 => (56, 57, 0)
  | 10, 25 => (34, 35, 29)
  | 10, 26 => (39, 40, 45)
  | 10, 30 => (24, 29, 45)
  | 11, 0 => (0, 26, 0)
  | 11, 1 => (0, 29, 0)
  | 11, 2 => (0, 25, 0)
  | 11, 3 => (0, 13, 0)
  | 11, 4 => (25, 29, 0)
  | 11, 14 => (0, 46, 0)
  | 11, 15 => (29, 13, 0)
  | 11, 16 | 11, 19 => (30, 45, 0)
  | 11, 17 => (45, 46, 0)
  | 11, 18 => (11, 45, 0)
  | 11, 20 | 11, 21 => (55, 0, 0)
  | 11, 22 => (58, 46, 0)
  | 11, 23 => (56, 0, 0)
  | 11, 25 => (34, 29, 0)
  | 11, 26 => (34, 35, 0)
  | 11, 27 | 11, 28 => (29, 34, 0)
  | 11, 29 => (29, 39, 0)
  | 11, 30 => (24, 45, 0)
  | 12, 0 | 12, 4 | 12, 6 => (25, 25, 0)
  | 12, 7 => (0, 3, 0)
  | 12, 8 => (25, 26, 0)
  | 12, 9 => (5, 5, 0)
  | 12, 10 => (29, 30, 0)
  | 12, 12 => (0, 1, 0)
  | 12, 14 => (46, 46, 0)
  | 12, 19 => (32, 32, 0)
  -- The vacuous chain starting at point 55 has every superproperty,
  -- including the property represented by point 55 itself.
  | 12, 18 | 14, 18 => (55, 55, 0)
  | 12, 20 | 12, 21 => (55, 55, 0)
  | 12, 23 => (56, 56, 0)
  | 12, 30 => (29, 45, 0)
  | 13, 3 | 13, 5 => (25, 0, 0)
  | 14, 0 | 14, 4 | 14, 6 => (25, 0, 0)
  | 14, 7 => (24, 0, 0)
  | 14, 8 => (30, 0, 0)
  | 14, 9 => (5, 0, 0)
  | 14, 14 => (46, 0, 0)
  | 14, 19 => (32, 0, 0)
  | 14, 20 | 14, 21 => (55, 0, 0)
  | 14, 23 => (56, 0, 0)
  | 15, 0 => (0, 26, 25)
  | 15, 7 => (0, 3, 0)
  | 15, 8 => (25, 26, 25)
  | 15, 10 => (29, 30, 29)
  | 15, 12 => (0, 1, 0)
  | 15, 20 | 15, 21 => (60, 55, 0)
  | 15, 23 => (26, 56, 0)
  | 15, 25 => (34, 29, 30)
  | 15, 26 => (34, 35, 36)
  | 15, 30 => (24, 45, 27)
  | _, _ => (0, 0, 0)

private abbrev wx (c : Nat) (p : Pred) : Point := (witness c p.val).1
private abbrev wy (c : Nat) (p : Pred) : Point := (witness c p.val).2.1
private abbrev wz (c : Nat) (p : Pred) : Point := (witness c p.val).2.2

private theorem functional_bad (p : Pred) : marked 9 p ≠ true →
    Rel (lo p) (wx 9 p) (wy 9 p) ∧ Rel (lo p) (wx 9 p) (wz 9 p) ∧ wy 9 p ≠ wz 9 p := by
  unfold Rel
  revert p
  decide +kernel

private theorem inverseFunctional_bad (p : Pred) : marked 10 p ≠ true →
    Rel (lo p) (wx 10 p) (wz 10 p) ∧ Rel (lo p) (wy 10 p) (wz 10 p) ∧ wx 10 p ≠ wy 10 p := by
  unfold Rel
  revert p
  decide +kernel

private theorem symmetric_bad (p : Pred) : marked 11 p ≠ true →
    Rel (lo p) (wx 11 p) (wy 11 p) ∧ ¬ Rel (lo p) (wy 11 p) (wx 11 p) := by
  unfold Rel
  revert p
  decide +kernel

private theorem asymmetric_bad (p : Pred) : marked 12 p ≠ true →
    Rel (lo p) (wx 12 p) (wy 12 p) ∧ Rel (lo p) (wy 12 p) (wx 12 p) := by
  unfold Rel
  revert p
  decide +kernel

private theorem reflexive_bad (p : Pred) : marked 13 p ≠ true →
    ¬ Rel (lo p) (wx 13 p) (wx 13 p) := by
  unfold Rel
  revert p
  decide +kernel

private theorem irreflexive_bad (p : Pred) : marked 14 p ≠ true →
    Rel (lo p) (wx 14 p) (wx 14 p) := by
  unfold Rel
  revert p
  decide +kernel

private theorem transitive_bad (p : Pred) : marked 15 p ≠ true →
    Rel (lo p) (wx 15 p) (wy 15 p) ∧ Rel (lo p) (wy 15 p) (wz 15 p) ∧
    ¬ Rel (lo p) (wx 15 p) (wz 15 p) := by
  unfold Rel
  revert p
  decide +kernel

/-! ## Counterexamples on the sample

These witnesses persist in any extension containing the sample as an
induced substructure. The chosen coordinates remain private. -/

theorem functional_counterexample {p : Pred} (h : ¬ Mem (ext 9) (pp p)) :
    ∃ x y z, Rel (lo p) x y ∧ Rel (lo p) x z ∧ y ≠ z :=
  ⟨_,_,_,functional_bad p h⟩

theorem inverseFunctional_counterexample {p : Pred} (h : ¬ Mem (ext 10) (pp p)) :
    ∃ x y z, Rel (lo p) x z ∧ Rel (lo p) y z ∧ x ≠ y :=
  ⟨_,_,_,inverseFunctional_bad p h⟩

theorem symmetric_counterexample {p : Pred} (h : ¬ Mem (ext 11) (pp p)) :
    ∃ x y, Rel (lo p) x y ∧ ¬ Rel (lo p) y x :=
  ⟨_,_,symmetric_bad p h⟩

theorem asymmetric_counterexample {p : Pred} (h : ¬ Mem (ext 12) (pp p)) :
    ∃ x y, Rel (lo p) x y ∧ Rel (lo p) y x :=
  ⟨_,_,asymmetric_bad p h⟩

theorem reflexive_counterexample {p : Pred} (h : ¬ Mem (ext 13) (pp p)) :
    ∃ x, ¬ Rel (lo p) x x :=
  ⟨_,reflexive_bad p h⟩

theorem irreflexive_counterexample {p : Pred} (h : ¬ Mem (ext 14) (pp p)) :
    ∃ x, Rel (lo p) x x :=
  ⟨_,irreflexive_bad p h⟩

theorem transitive_counterexample {p : Pred} (h : ¬ Mem (ext 15) (pp p)) :
    ∃ x y z, Rel (lo p) x y ∧ Rel (lo p) y z ∧ ¬ Rel (lo p) x z :=
  ⟨_,_,_,transitive_bad p h⟩

/-! ## Exact classifications on arbitrary nodes -/

theorem functional_iff (p : Pred) :
    member 9 (prop p) ↔ ∀ x y z, edge p x y → edge p x z → y = z := by
  rw [member,point_prop]
  constructor
  · intro mark x y z xy xz
    obtain ⟨f,_,sep,_,bounds⟩ := project x y z
    obtain ⟨_,upXY,_,_,_,upXZ⟩ := bounds p
    exact sep (functional_sound (functional_ok p mark) _ _ _ (upXY xy) (upXZ xz))
  · intro fn
    apply Classical.byContradiction
    intro miss
    obtain ⟨xy,xz,ne⟩ := functional_bad p miss
    exact ne (embed_injective (fn _ _ _ ((sample p _ _).mpr xy) ((sample p _ _).mpr xz)))

theorem inverseFunctional_iff (p : Pred) :
    member 10 (prop p) ↔ ∀ x y z, edge p x z → edge p y z → x = y := by
  rw [member,point_prop]
  constructor
  · intro mark x y z xz yz
    obtain ⟨f,sep,_,_,bounds⟩ := project x y z
    obtain ⟨_,_,_,upYZ,_,upXZ⟩ := bounds p
    exact sep (functional_sound (inverseFunctional_ok p mark) _ _ _
      ((reversedUpper_iff p _ _).mpr (upXZ xz)) ((reversedUpper_iff p _ _).mpr (upYZ yz)))
  · intro fn
    apply Classical.byContradiction
    intro miss
    obtain ⟨xz,yz,ne⟩ := inverseFunctional_bad p miss
    exact ne (embed_injective (fn _ _ _ ((sample p _ _).mpr xz) ((sample p _ _).mpr yz)))

theorem symmetric_iff (p : Pred) :
    member 11 (prop p) ↔ ∀ x y, edge p x y → edge p y x := by
  rw [member,point_prop]
  constructor
  · intro mark x y xy
    obtain ⟨f,_,_,_,bounds⟩ := project x y x
    obtain ⟨_,upXY,downYX,_⟩ := bounds p
    exact downYX ((reversed_iff p _ _).mp (below_at (symmetric_ok p mark) _ (upXY xy)))
  · intro sym
    apply Classical.byContradiction
    intro miss
    obtain ⟨xy,notYX⟩ := symmetric_bad p miss
    exact notYX ((sample p _ _).mp (sym _ _ ((sample p _ _).mpr xy)))

theorem asymmetric_iff (p : Pred) :
    member 12 (prop p) ↔ ∀ x y, edge p x y → ¬ edge p y x := by
  rw [member,point_prop]
  constructor
  · intro mark x y xy yx
    obtain ⟨f,_,_,_,bounds⟩ := project x y x
    obtain ⟨_,upXY,_,upYX,_⟩ := bounds p
    exact apart_at (asymmetric_ok p mark) _ (upXY xy) ((reversedUpper_iff p _ _).mpr (upYX yx))
  · intro asym
    apply Classical.byContradiction
    intro miss
    obtain ⟨xy,yx⟩ := asymmetric_bad p miss
    exact asym _ _ ((sample p _ _).mpr xy) ((sample p _ _).mpr yx)

theorem reflexive_iff (p : Pred) :
    member 13 (prop p) ↔ ∀ x, edge p x x := by
  rw [member,point_prop]
  constructor
  · intro mark x
    obtain ⟨f,_,_,_,bounds⟩ := project x x x
    exact (bounds p).1 (below_at (reflexive_ok p mark) _ ((diag_iff (f x) (f x)).mpr rfl))
  · intro refl
    apply Classical.byContradiction
    intro miss
    exact reflexive_bad p miss ((sample p _ _).mp (refl _))

theorem irreflexive_iff (p : Pred) :
    member 14 (prop p) ↔ ∀ x, ¬ edge p x x := by
  rw [member,point_prop]
  constructor
  · intro mark x xx
    obtain ⟨f,_,_,_,bounds⟩ := project x x x
    exact apart_at (irreflexive_ok p mark) _ ((diag_iff (f x) (f x)).mpr rfl) ((bounds p).2.1 xx)
  · intro irrefl
    apply Classical.byContradiction
    intro miss
    exact irrefl _ ((sample p _ _).mpr (irreflexive_bad p miss))

theorem transitive_iff (p : Pred) :
    member 15 (prop p) ↔ ∀ x y z, edge p x y → edge p y z → edge p x z := by
  rw [member,point_prop]
  constructor
  · intro mark x y z xy yz
    obtain ⟨f,_,_,_,bounds⟩ := project x y z
    obtain ⟨_,upXY,_,upYZ,downXZ,_⟩ := bounds p
    exact downXZ (transitiveInto_sound (transitive_ok p mark) _ _ _ (upXY xy) (upYZ yz))
  · intro trans
    apply Classical.byContradiction
    intro miss
    obtain ⟨xy,yz,notXZ⟩ := transitive_bad p miss
    exact notXZ ((sample p _ _).mp
      (trans _ _ _ ((sample p _ _).mpr xy) ((sample p _ _).mpr yz)))

#print axioms functional_iff
#print axioms inverseFunctional_iff
#print axioms symmetric_iff
#print axioms asymmetric_iff
#print axioms reflexive_iff
#print axioms irreflexive_iff
#print axioms transitive_iff
end L4Factoidal.OWL.RdfBased.Model
