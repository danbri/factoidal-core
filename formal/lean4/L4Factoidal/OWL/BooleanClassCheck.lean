/-
A sufficient entailment test for the Boolean and object restriction fragment of OWL 2
Direct Semantics (2012), Tables 4, 5 and 10. See DirectBooleanClasses
for the interpretation laws, which have no computational bounds.

Fix one arbitrary object. An atom asks whether that object is in a
named class, equals an individual, has a lower bound on its successors,
or satisfies a universal restriction. We allow every
truth assignment, including assignments with several true individual
atoms. No unique name assumption is needed. Success suffices for
entailment. Failure, including a resource limit, leaves the goal open.
-/
import L4Factoidal.OWL.DirectBooleanClasses
import L4Factoidal.OWL.CardinalBoundsCheck

namespace L4Factoidal.OWL.BooleanClassCheck
open L4Factoidal.RDF Struct

local instance : DecidableEq Individual := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

local instance : DecidableEq ObjPropExpr := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

private inductive Atom where
  | member (c : WfIri)
  | equal (i : Individual)
  | lower (n : Nat) (p : ObjPropExpr)
  | universal (p : ObjPropExpr) (c : WfIri)
  deriving DecidableEq

private abbrev Val := Atom → Bool

/-- A Boolean test and a proof that it reads only the listed atoms. -/
private structure Formula where
  ok : Bool
  atoms : List Atom
  run : Val → Bool
  congr : ∀ {f g : Val}, (∀ a ∈ atoms, f a = g a) → run f = run g

private def unsupported : Formula := ⟨false, [], fun _ => false, fun _ => rfl⟩

private def atom (a : Atom) : Formula :=
  ⟨true, [a], fun f => f a, fun eq => eq a (by simp)⟩

private def neg (p : Formula) : Formula :=
  ⟨p.ok, p.atoms, fun f => !p.run f, fun eq => congrArg (!·) (p.congr eq)⟩

private def combine (op : List Bool → Bool) (ps : List Formula) : Formula where
  ok := ps.all Formula.ok
  atoms := ps.flatMap Formula.atoms
  run f := op (ps.map fun p => p.run f)
  congr eq := congrArg op (List.map_congr_left fun p hp => p.congr fun a ha =>
    eq a (List.mem_flatMap.mpr ⟨p, hp, ha⟩))

private def meet := combine (·.all id)
private def join := combine (·.any id)
private def implies (p q : Formula) := join [neg p, q]
private def uniform (ps : List Formula) := join [meet ps, neg (join ps)]

private def namedClass (c : WfIri) : Formula :=
  if c = DS.thing then meet []
  else if c = DS.nothing then join []
  else atom (.member c)

private def minimum (n : Nat) (p : ObjPropExpr) : Formula :=
  if n = 0 then meet [] else atom (.lower n p)

-- Filler emptiness has to hold at every successor. Only replace the
-- universal test by zero successors when the premises justify it.
private def universal (xs : List Axiom) (p : ObjPropExpr) (c : WfIri) : Formula :=
  if CardinalBoundsCheck.empty xs (.cls c) then neg (minimum 1 p)
  else implies (minimum 1 p) (atom (.universal p c))

private def readExpr (xs : List Axiom) : Nat → ClassExpr → Formula
  | 0, _ => unsupported
  | _ + 1, .cls c => namedClass c
  | _ + 1, .oneOf is => join (is.map fun i => atom (.equal i))
  | d + 1, .intersection cs => meet (cs.map (readExpr xs d))
  | d + 1, .union cs => join (cs.map (readExpr xs d))
  | d + 1, .complement c => neg (readExpr xs d c)
  | _ + 1, .someValuesFrom p (.cls c) => if c = DS.thing then minimum 1 p else unsupported
  | _ + 1, .allValuesFrom p (.cls c) => universal xs p c
  | _ + 1, .minCard k p none => minimum k p
  | _ + 1, .maxCard k p none => neg (minimum (k+1) p)
  | _ + 1, .exactCard k p none => meet [minimum k p, neg (minimum (k+1) p)]
  | _, _ => unsupported

-- Search limits belong to this procedure alone. Export them so that
-- observations state the limits used for the run.
def maxDepth : Nat := 8
def maxAxioms : Nat := 128
def maxOccurrences : Nat := 128
def maxAtoms : Nat := 11

private def read (xs : List Axiom) : Axiom → Formula
  | .subClassOf _ c d => implies (readExpr xs maxDepth c) (readExpr xs maxDepth d)
  | .equivalentClasses _ cs => uniform (cs.map (readExpr xs maxDepth))
  | .classAssertion _ c i => implies (atom (.equal i)) (readExpr xs maxDepth c)
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => meet []
  | _ => unsupported

private def branches (p : Formula) : List Atom → Val → Bool
  | [], f => p.run f
  | a :: rest, f =>
    branches p rest (fun b => if b = a then false else f b) &&
    branches p rest (fun b => if b = a then true else f b)

private def valid (p : Formula) : Bool :=
  p.ok && decide (p.atoms.length ≤ maxOccurrences) &&
    let atoms := p.atoms.eraseDups
    decide (atoms.length ≤ maxAtoms) && branches p atoms (fun _ => false)

/-- Inputs enumerate resolved axiom closures. Unsupported premises may
be dropped. Every conclusion must be supported. The limits are eight
expression levels, 128 axioms and 128 atom occurrences in the test,
and at most 2048 truth assignments. -/
def check (xs ys : List Axiom) : Bool :=
  decide (xs.length + ys.length ≤ maxAxioms) &&
    valid (implies (meet ((xs.map (read xs)).filter Formula.ok)) (meet (ys.map (read xs))))

private theorem branches_sound (p : Formula) (g : Val) (as : List Atom) (f : Val)
    (h : branches p as f = true)
    (eq : ∀ a ∈ p.atoms, a ∉ as → f a = g a) : p.run g = true := by
  induction as generalizing f with
  | nil => exact (p.congr (fun a ha => eq a ha (by simp))).symm.trans h
  | cons a as ih =>
    rw [branches, Bool.and_eq_true] at h
    have step (b : Atom) (hb : b ∈ p.atoms) (out : b ∉ as) :
        (if b = a then g a else f b) = g b := by
      split
      · subst_vars; rfl
      · exact eq b hb (by simp [*])
    cases hg : g a
    · exact ih _ h.1 (by simpa only [hg] using step)
    · exact ih _ h.2 (by simpa only [hg] using step)

private theorem valid_sound (p : Formula) (h : valid p = true) :
    p.ok = true ∧ ∀ g, p.run g = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact ⟨h.1.1, fun g => branches_sound p g _ _ h.2.2
    (fun a ha out => absurd (List.mem_eraseDups.mpr ha) out)⟩

private theorem meet_run (ps : List Formula) (g : Val) :
    (meet ps).run g = true ↔ ∀ p ∈ ps, p.run g = true := by
  simp [meet, combine, List.all_eq_true]

private theorem join_run (ps : List Formula) (g : Val) :
    (join ps).run g = true ↔ ∃ p ∈ ps, p.run g = true := by
  simp [join, combine, List.any_eq_true]

private theorem join_map_run {α : Type} (cs : List α) (f : α → Formula) (g : Val) :
    (join (cs.map f)).run g = true ↔ ∃ c, ∃ _ : c ∈ cs, (f c).run g = true := by
  rw [join_run]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    exact ⟨c, hc, h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨f c, List.mem_map_of_mem hc, h⟩

private theorem uniform_ok (ps : List Formula) :
    (uniform ps).ok = true ↔ ∀ p ∈ ps, p.ok = true := by
  simp [uniform, join, meet, neg, combine, List.all_eq_true]

private theorem implies_run (p q : Formula) (g : Val) :
    (implies p q).run g = true ↔ (p.run g = true → q.run g = true) := by
  simp [implies, join, neg, combine]
  cases p.run g <;> simp

private theorem implies_ok (p q : Formula) :
    (implies p q).ok = true ↔ p.ok = true ∧ q.ok = true := by
  simp [implies, join, neg, combine]

private theorem uniform_run (ps : List Formula) (g : Val) :
    (uniform ps).run g = true ↔
      (∀ p ∈ ps, p.run g = true) ∨ (∀ p ∈ ps, ¬ p.run g = true) := by
  simp only [uniform, join_run, List.mem_cons, List.not_mem_nil, or_false,
    or_and_right, exists_or, exists_eq_left, meet_run]
  change _ ∨ (!(join ps).run g) = true ↔ _
  rw [Bool.not_eq_true', ← Bool.not_eq_true, join_run]
  simp

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    (I : DS.Interpretation v Obj Data)

/-- Truth assignment induced at a point of an arbitrary interpretation. -/
private noncomputable def atPoint (x : Obj) : Val := by
  classical
  exact fun
    | .member c => decide (I.cls c x)
    | .equal i => decide (I.individual i = x)
    | .lower n p => decide (I.expr (.minCard n p none) x)
    | .universal p c => decide (I.expr (.allValuesFrom p (.cls c)) x)

private theorem namedClass_run (x : Obj) (c : WfIri) :
    (namedClass c).run (atPoint I x) = true ↔ I.cls c x := by
  unfold namedClass
  split
  · subst_vars
    simp [meet_run, I.thing]
  · split
    · subst_vars
      simp [join_run, I.nothing]
    · simp [atom, atPoint]

private theorem minimum_run (x : Obj) (n : Nat) (p : ObjPropExpr) :
    (minimum n p).run (atPoint I x) = true ↔ I.expr (.minCard n p none) x := by
  unfold minimum
  split
  · subst n
    simp only [meet_run, List.not_mem_nil, false_implies, DS.Interpretation.expr]
    exact ⟨fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun _ _ => trivial⟩
  · simp [atom, atPoint]

variable {xs : List Axiom} (sat : I.Satisfies fun a => a ∈ xs)

include sat in
private theorem universal_run (x : Obj) (p : ObjPropExpr) (c : WfIri) :
    (universal xs p c).run (atPoint I x) = true ↔ I.expr (.allValuesFrom p (.cls c)) x := by
  unfold universal
  split
  · rename_i h
    rw [I.all_empty_iff_no_successor p (CardinalBoundsCheck.empty_sound sat h) x, ← minimum_run]
    simp [neg]
  · rw [implies_run, minimum_run, I.all_iff_if_successor p (.cls c) x]
    simp [atom, atPoint]

include sat in
private theorem readExpr_run (x : Obj) (d : Nat) (c : ClassExpr)
    (h : (readExpr xs d c).ok = true) :
    (readExpr xs d c).run (atPoint I x) = true ↔ I.expr c x := by
  induction d generalizing c with
  | zero => contradiction
  | succ d ih =>
    cases c <;> (try simp only [readExpr] at h ⊢) <;> try contradiction
    · exact (namedClass_run I x _).trans (by rw [DS.Interpretation.expr])
    · simp only [meet, combine, List.all_eq_true, List.forall_mem_map] at h
      simp only [meet_run, List.forall_mem_map, DS.Interpretation.expr]
      exact forall_congr' fun c => forall_congr' fun hc => ih c (h c hc)
    · simp only [join, combine, List.all_eq_true, List.forall_mem_map] at h
      simp only [join_map_run, DS.Interpretation.expr]
      exact exists_congr fun c => exists_congr fun hc => ih c (h c hc)
    · rw [DS.Interpretation.expr, ← ih _ h]
      simp [neg]
    · simp [join_map_run, atom, atPoint, DS.Interpretation.expr]

    · rename_i p c
      cases c <;> simp only [readExpr] at h ⊢ <;> try contradiction
      split at h <;> try contradiction
      subst_vars
      simpa only [if_true] using (minimum_run I x 1 p).trans (I.some_thing_iff_min_one p x).symm
    · rename_i p c
      cases c <;> simp only [readExpr] at h ⊢ <;> try contradiction
      exact universal_run I sat x p _
    · rename_i k p q
      cases q <;> simp only [readExpr] at h ⊢ <;> try contradiction
      exact minimum_run I x k p
    · rename_i k p q
      cases q <;> simp only [readExpr] at h ⊢ <;> try contradiction
      simp only [neg, Bool.not_eq_true', ← Bool.not_eq_true, minimum_run, DS.Interpretation.expr]
    · rename_i k p q
      cases q <;> simp only [readExpr] at h ⊢ <;> try contradiction
      simp [meet_run, neg, ← Bool.not_eq_true, minimum_run, DS.Interpretation.expr]

include sat in
private theorem read_iff (a : Axiom) (h : (read xs a).ok = true) :
    I.holds a ↔ ∀ x, (read xs a).run (atPoint I x) = true := by
  cases a <;> simp only [read] at h ⊢ <;> try contradiction
  case subClassOf =>
    obtain ⟨hc, hd⟩ := (implies_ok _ _).mp h
    simp only [DS.Interpretation.holds, implies_run, readExpr_run I sat _ _ _ hc, readExpr_run I sat _ _ _ hd]
  case equivalentClasses =>
    rw [uniform_ok, List.forall_mem_map] at h
    rw [I.equivalentClasses_iff_uniform]
    simp only [uniform_run, List.forall_mem_map]
    exact forall_congr' fun x => or_congr
      (forall_congr' fun c => forall_congr' fun hc => (readExpr_run I sat x _ c (h c hc)).symm)
      (forall_congr' fun c => forall_congr' fun hc => not_congr (readExpr_run I sat x _ c (h c hc)).symm)
  case classAssertion =>
    have hc := ((implies_ok _ _).mp h).2
    rw [I.classAssertion_iff_pointwise]
    simp only [implies_run, readExpr_run I sat _ _ _ hc]
    simp [atom, atPoint]
  all_goals simp [DS.Interpretation.holds, meet_run]

theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v _ _).mpr
  intro U W J sat
  apply J.satisfies_model
  obtain ⟨ok, pass⟩ := valid_sound _ ((Bool.and_eq_true _ _).mp h).2
  have goals := ((implies_ok _ _).mp ok).2
  intro a ha
  apply (read_iff J sat a (List.all_eq_true.mp goals _ (List.mem_map_of_mem ha))).mpr
  intro x
  have test := (implies_run _ _ _).mp (pass (atPoint J x))
  refine (meet_run _ _).mp (test ?_) _ (List.mem_map_of_mem ha)
  apply (meet_run _ _).mpr
  intro p hp
  obtain ⟨mem, supported⟩ := List.mem_filter.mp hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mem
  exact (read_iff J sat b supported).mp (sat b hb) x

#print axioms sound

end L4Factoidal.OWL.BooleanClassCheck
