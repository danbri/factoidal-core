/-
OWL 2 Structural Specification §11.2, second edition.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

Characterise exactly the paths forced by the first order condition
in the Recommendation. OP denotes a named property. OPE can also
be an inverse expression. Only a path to a named property permits
the first operand of the entire comparison to change orientation.
-/
import L4Factoidal.OWL.GlobalHierarchy

namespace L4Factoidal.OWL.Struct.DL
open Structural Imports

/-- A nonempty path. Retain the distinction between an actual cycle
and the empty suffix of a path. -/
inductive RolePath (edge : RoleRelation) : RoleRelation where
  | single {p q} : edge p q → RolePath edge p q
  | cons {p q r} : edge p q → RolePath edge q r → RolePath edge p r

variable {ax : AxiomId → Prop} {p q r : ObjPropExpr} {E : RoleRelation}

theorem RolePath.trans (a : RolePath E p q) (b : RolePath E q r) : RolePath E p r := by
  induction a with
  | single h => exact .cons h b
  | cons h _ ih => exact .cons h (ih b)

theorem RolePath.last_iff : RolePath E p q ↔ ∃ x, Closure E p x ∧ E x q := by
  constructor
  · intro h
    induction h with
    | single e => exact ⟨_,.self,e⟩
    | cons e _ ih =>
      obtain ⟨x,path,last⟩ := ih
      exact ⟨x,least (.step .self e) (fun _ _ h f => .step h f) _ path,last⟩
  · rintro ⟨x,path,last⟩
    induction path generalizing q with
    | self => exact .single last
    | step _ e ih => exact (ih e).trans (.single last)

/-- Permit a change of left orientation along a prefix that ends at
a named property. The right orientation of each edge is unchanged. -/
def Oriented (ax : AxiomId → Prop) (p q : ObjPropExpr) : Prop :=
  Comparison ax p q ∨ Comparison ax (inv p) q

theorem RolePath.invert_first (h : RolePath (Oriented ax) p q) :
    RolePath (Oriented ax) (inv p) q := by
  have flip {a b} (e : Oriented ax a b) : Oriented ax (inv a) b := by
    unfold Oriented
    rw [inv_inv]
    exact e.symm
  cases h with
  | single e => exact .single (flip e)
  | cons e h => exact .cons (flip e) h

theorem Forced.oriented (f : Forced ax p q) : RolePath (Oriented ax) p q := by
  induction f with
  | chain e => exact .single (.inl e)
  | forward _ ih | backward _ ih => exact ih.invert_first
  | trans _ _ a b => exact a.trans b

theorem Forced.invert_left {i} (f : Forced ax p (.prop i)) :
    Forced ax (inv p) (.prop i) := by
  cases p with
  | prop _ => exact f.forward
  | inverse _ => exact f.backward

theorem RolePath.to_named {i} (h : RolePath (Oriented ax) p (.prop i)) :
    Forced ax p (.prop i) := by
  suffices ∀ q, RolePath (Oriented ax) p q → q = .prop i → Forced ax p (.prop i) from
    this _ h rfl
  clear h
  intro q path
  induction path with
  | single e =>
    rintro rfl
    rcases e with e | e
    · exact .chain e
    · simpa only [inv_inv] using (Forced.chain e).invert_left
  | cons e _ ih =>
    intro eq
    rcases e with e | e
    · exact .trans (.chain e) (ih eq)
    · simpa only [inv_inv] using ((Forced.chain e).trans (ih eq)).invert_left

theorem RolePath.strict (h : RolePath (Comparison ax) p q) : Forced ax p q := by
  induction h with
  | single e => exact .chain e
  | cons e _ ih => exact .trans (.chain e) ih

/-- An ordinary path suffices. Otherwise there must be a named
intermediate (possibly the destination) where changes of orientation
can be justified. After that point the suffix needs only raw edges. -/
theorem forced_iff_paths :
    Forced ax p q ↔ RolePath (Comparison ax) p q ∨
      ∃ i, RolePath (Oriented ax) p (.prop i) ∧ Closure (Comparison ax) (.prop i) q := by
  constructor
  · intro f
    induction f with
    | chain h => exact .inl (.single h)
    | forward h _ => exact .inr ⟨_,h.forward.oriented,.self⟩
    | backward h _ => exact .inr ⟨_,h.backward.oriented,.self⟩
    | trans f _ a b =>
      rcases b with t | ⟨i,h,tail⟩
      · rcases a with s | ⟨i,h,tail⟩
        · exact .inl (s.trans t)
        obtain ⟨x,path,e⟩ := RolePath.last_iff.mp t
        exact .inr ⟨i,h,.step (least tail (fun _ _ h e => .step h e) _ path) e⟩
      · exact .inr ⟨i,f.oriented.trans h,tail⟩
  · rintro (path | ⟨i,h,tail⟩)
    · exact path.strict
    · exact least h.to_named (fun _ _ f e => f.trans (.chain e)) _ tail

/-- Only a left endpoint of a required comparison, in one of its
two orientations, can start a forced comparison. -/
theorem Forced.first (f : Forced ax p q) : ∃ r, Oriented ax p r := by
  cases f.oriented with
  | single e | cons e _ => exact ⟨_, e⟩

#print axioms Forced.first
#print axioms RolePath.trans
#print axioms RolePath.last_iff
#print axioms RolePath.invert_first
#print axioms Forced.oriented
#print axioms Forced.invert_left
#print axioms RolePath.to_named
#print axioms RolePath.strict
#print axioms forced_iff_paths
end L4Factoidal.OWL.Struct.DL
