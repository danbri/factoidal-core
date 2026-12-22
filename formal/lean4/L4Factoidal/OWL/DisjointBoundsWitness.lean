/-
A family of countermodels under OWL 2 Direct Semantics (2012),
Tables 4, 5 and 6.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Assign two subproperties disjoint intervals of successors in the
natural numbers. Use their union for the superproperty and each
interval for its named range. Search uses the bounds in the proposed
conclusion and the range names in the premise. It checks the entire
premise and refutes one conclusion axiom under every assignment.

Only the proofs refer to enumerations of the intervals. Executable
search uses endpoint arithmetic regardless of the size of the bounds.
Failure leaves entailment open.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL.DisjointBoundsWitness
open L4Factoidal.RDF Struct

private structure Block where
  prop : WfIri
  cls : WfIri
  size : Nat

private structure Plan where
  left : Block
  right : Block
  sup : WfIri

private def ordinary (p : WfIri) : Prop := p ≠ DS.topObject ∧ p ≠ DS.bottomObject
private def proper (c : WfIri) : Prop := c ≠ DS.thing ∧ c ≠ DS.nothing

private def Valid (z : Plan) : Prop :=
  ordinary z.left.prop ∧ ordinary z.right.prop ∧ ordinary z.sup ∧
  proper z.left.cls ∧ proper z.right.cls ∧ z.left.cls ≠ z.right.cls ∧
  z.left.prop ≠ z.right.prop ∧ z.left.prop ≠ z.sup ∧ z.right.prop ≠ z.sup

private instance (z : Plan) : Decidable (Valid z) := by
  unfold Valid ordinary proper
  infer_instance

private def demand : ClassExpr → Option (WfIri × Nat)
  | .minCard n (.prop p) _ | .exactCard n (.prop p) _ => some (p,n)
  | _ => none

private def fromRange (p : WfIri) (n : Nat) : Axiom → Option Block
  | .objectPropertyRange _ (.prop q) (.cls c) => if p = q then some ⟨p,c,n⟩ else none
  | _ => none

private def candidates (xs : List Axiom) (cs : List ClassExpr) : List Block :=
  (cs.filterMap demand).flatMap fun (p,n) => xs.filterMap (fromRange p n)

private def accepted (z : Plan) : Axiom → Bool
  | .subObjectPropertyOf _ (.single (.prop p)) (.prop q) =>
    decide ((p = z.left.prop ∨ p = z.right.prop) ∧ q = z.sup)
  | .objectPropertyRange _ (.prop p) (.cls c) =>
    decide ((p = z.left.prop ∧ c = z.left.cls) ∨ (p = z.right.prop ∧ c = z.right.cls))
  | .disjointClasses _ cs => cs.all fun
    | .cls c => decide (c = z.left.cls ∨ c = z.right.cls)
    | _ => false
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

private def qualifies (b : Block) (r : Option ClassExpr) : Bool :=
  r.all fun
    | .cls c => decide (c = b.cls ∨ c = DS.thing)
    | _ => false

private def meets (b : Block) : ClassExpr → Bool
  | .minCard n (.prop p) r => decide (p = b.prop ∧ n ≤ b.size) && qualifies b r
  | .exactCard n (.prop p) r => decide (p = b.prop ∧ n = b.size) && qualifies b r
  | _ => false

private def works (xs : List Axiom) (cs : List ClassExpr) (k : Nat) (z : Plan) : Bool :=
  decide (Valid z ∧ z.left.size + z.right.size < k) &&
  cs.all (fun c => meets z.left c || meets z.right c) &&
  xs.all (accepted z)

private def refutes (xs : List Axiom) : Axiom → Bool
  | .subClassOf _ (.intersection cs) (.minCard k (.prop r) _) =>
    let bs := candidates xs cs
    bs.any fun l => bs.any fun u => works xs cs k ⟨l,u,r⟩
  | _ => false

def check (xs ys : List Axiom) : Bool := ys.any (refutes xs)

/-- Only set membership matters for the premise and conclusion. -/
theorem check_congr {xs xs' ys ys' : List Axiom}
    (left : ∀ a, a ∈ xs ↔ a ∈ xs') (right : ∀ a, a ∈ ys ↔ a ∈ ys') :
    check xs ys = check xs' ys' := by
  have bs (cs : List ClassExpr) (b : Block) :
      b ∈ candidates xs cs ↔ b ∈ candidates xs' cs := by
    simp only [candidates, List.mem_flatMap, List.mem_filterMap, left]
  have ok : works xs = works xs' := by
    funext cs k z
    rw [Bool.eq_iff_iff]
    simp only [works, Bool.and_eq_true, List.all_eq_true, left]
  have step : refutes xs = refutes xs' := by
    funext ax
    unfold refutes
    split
    · rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, bs, ok]
    · rfl
  rw [Bool.eq_iff_iff]
  simp only [check, List.any_eq_true, right, step]

private def segment (lo n y : Nat) : Prop := lo ≤ y ∧ y < lo + n

private def classes (z : Plan) (c : WfIri) (y : Nat) : Prop :=
  c = DS.thing ∨ c ≠ DS.nothing ∧
    ((c = z.left.cls ∧ segment 0 z.left.size y) ∨
     (c = z.right.cls ∧ segment z.left.size z.right.size y))

private def roles (z : Plan) (p : WfIri) (y : Nat) : Prop :=
  p = DS.topObject ∨ p ≠ DS.bottomObject ∧
    ((p = z.left.prop ∧ segment 0 z.left.size y) ∨
     (p = z.right.prop ∧ segment z.left.size z.right.size y) ∨
     (p = z.sup ∧ segment 0 (z.left.size + z.right.size) y))

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    {z : Plan} {xs : List Axiom}

private def model (z : Plan) : DS.Interpretation v Nat (Option V) where
  objNonempty := ⟨0⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls := classes z
  obj p _ := roles z p
  dp p _ _ := p = DS.topData
  named _ := 0
  anonymous _ := 0
  datatype t y := t = DS.rdfsLiteral ∨ ∃ a, D.space t a ∧ some a = y
  isNamed _ := True
  thing _ := .inl rfl
  nothing _ := by simp [classes]; decide
  topObject _ _ := .inl rfl
  bottomObject _ _ := by simp [roles]; decide
  topData _ _ := rfl
  bottomData _ _ := by decide
  literalTop _ := .inl rfl
  agrees _ ht _ := or_iff_right (fun eq => D.excludesLiteral (eq ▸ ht))
  named_mem _ _ := trivial

variable (good : Valid z)
include good

private theorem leftClass (y : Nat) : classes z z.left.cls y ↔ segment 0 z.left.size y := by
  obtain ⟨_,_,_,ha,_,ne,_⟩ := good
  simp [classes, ha.1, ha.2, ne]

private theorem rightClass (y : Nat) :
    classes z z.right.cls y ↔ segment z.left.size z.right.size y := by
  obtain ⟨_,_,_,_,hb,ne,_⟩ := good
  simp [classes, hb.1, hb.2, Ne.symm ne]

private theorem leftRole (y : Nat) : roles z z.left.prop y ↔ segment 0 z.left.size y := by
  obtain ⟨hp,_,_,_,_,_,pq,pr,_⟩ := good
  simp [roles, hp.1, hp.2, pq, pr]

private theorem rightRole (y : Nat) :
    roles z z.right.prop y ↔ segment z.left.size z.right.size y := by
  obtain ⟨_,hq,_,_,_,_,pq,_,qr⟩ := good
  simp [roles, hq.1, hq.2, Ne.symm pq, qr]

private theorem superRole (y : Nat) :
    roles z z.sup y ↔ segment 0 (z.left.size + z.right.size) y := by
  obtain ⟨_,_,hr,_,_,_,_,pr,qr⟩ := good
  simp [roles, hr.1, hr.2, Ne.symm pr, Ne.symm qr]

private theorem disjoint {cs : List ClassExpr}
    (all : ∀ a ∈ cs, a = .cls z.left.cls ∨ a = .cls z.right.cls) :
    (model v z).disjoint cs := by
  intro a ha b hb ne y both
  rcases all a ha with rfl | rfl <;> rcases all b hb with rfl | rfl <;> try contradiction
  all_goals
    simp only [DS.Interpretation.expr, model, leftClass good, rightClass good, segment] at both
    omega

private theorem accepted_sound {a : Axiom} (h : accepted z a = true) :
    (model v z).holds a := by
  unfold accepted at h
  split at h
  · rw [DS.Interpretation.holds_sub_single]
    obtain ⟨l | r,rfl⟩ := of_decide_eq_true h
    all_goals
      subst_vars
      simp only [DS.Interpretation.op, model, leftRole good, rightRole good, superRole good, segment]
      intro x y
      omega
  · rcases of_decide_eq_true h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      simp only [DS.Interpretation.holds, DS.Interpretation.op, DS.Interpretation.expr, model,
        leftRole good, rightRole good, leftClass good, rightClass good]
      exact fun _ _ => id
  · apply disjoint v good
    intro c hc
    have hit := List.all_eq_true.mp h c hc
    split at hit <;> try contradiction
    rcases of_decide_eq_true hit with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  all_goals first | exact True.intro | contradiction

omit good in
private theorem size_iff {J : DS.Interpretation v Nat (Option V)} {b : Block} {lo : Nat}
    {r : Option ClassExpr}
    (role : ∀ y, J.op (.prop b.prop) 0 y ↔ segment lo b.size y)
    (cls : ∀ y, J.cls b.cls y ↔ segment lo b.size y)
    (qual : qualifies b r = true) (k : Nat) :
    Direct.AtLeast k (fun y => J.op (.prop b.prop) 0 y ∧ ∀ c ∈ r, J.expr c y) ↔ k ≤ b.size := by
  have same (y : Nat) : y ∈ List.range' lo b.size ↔
      J.op (.prop b.prop) 0 y ∧ ∀ c ∈ r, J.expr c y := by
    rw [List.mem_range'_1, role]
    refine ⟨fun h => ⟨h,?_⟩, And.left⟩
    intro c hc
    cases hc
    simp only [qualifies, Option.all_some] at qual
    split at qual <;> try contradiction
    rcases of_decide_eq_true qual with rfl | rfl
    · rw [DS.Interpretation.expr]
      exact (cls y).mpr h
    · rw [DS.Interpretation.expr]
      exact J.thing y
  simpa only [List.length_range'] using
    Direct.atLeast_iff_length (List.range' lo b.size) (List.nodup_range' 1) same k

omit good in
private theorem meets_sound {J : DS.Interpretation v Nat (Option V)} {b : Block} {lo : Nat}
    {c : ClassExpr}
    (role : ∀ y, J.op (.prop b.prop) 0 y ↔ segment lo b.size y)
    (cls : ∀ y, J.cls b.cls y ↔ segment lo b.size y)
    (hit : meets b c = true) : J.expr c 0 := by
  unfold meets at hit
  split at hit <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
    obtain ⟨⟨rfl,cmp⟩,qual⟩ := hit
    simp only [DS.Interpretation.expr, size_iff v role cls qual]
    omega

private theorem fails {ann : List Annotation} {cs : List ClassExpr} {k : Nat} {r : Option ClassExpr}
    (fits : ∀ c ∈ cs, meets z.left c = true ∨ meets z.right c = true)
    (large : z.left.size + z.right.size < k) (σ : String → Nat) :
    ¬ ((model v z).reassign σ).holds
      (.subClassOf ann (.intersection cs) (.minCard k (.prop z.sup) r)) := by
  let J := (model v z).reassign σ
  have member : J.expr (.intersection cs) 0 := by
    rw [DS.Interpretation.expr]
    intro c hc
    rcases fits c hc with l | u
    · exact meets_sound v (J := J) (leftRole good) (leftClass good) l
    · exact meets_sound v (J := J) (rightRole good) (rightClass good) u
  intro claim
  have many := claim 0 member
  rw [DS.Interpretation.expr] at many
  have upper := Direct.atLeast_le_length (List.range (z.left.size + z.right.size))
    (fun y hy => List.mem_range.mpr (by
      have edge := (superRole good y).mp hy.1
      simpa only [Nat.zero_add] using edge.2)) many
  rw [List.length_range] at upper
  exact Nat.not_lt_of_le upper large

omit good in
theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (h : check xs ys = true) :
    ¬ DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  obtain ⟨a,mem,hit⟩ := List.any_eq_true.mp h
  unfold refutes at hit
  split at hit <;> try contradiction
  next ann cs k r q =>
    simp only [List.any_eq_true, works, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true] at hit
    obtain ⟨l,_,u,_,⟨⟨valid,large⟩,fits⟩,all⟩ := hit
    let J := model v ⟨l,u,r⟩
    have sat : J.Satisfies (fun b => b ∈ xs) :=
      fun b hb => accepted_sound v valid (all b hb)
    intro entails
    obtain ⟨σ,holds⟩ := entails _ _ J (J.satisfies_model sat)
    exact fails v valid fits large σ (ann := ann) (r := q) (holds _ mem)

#print axioms check_congr
#print axioms sound
end L4Factoidal.OWL.DisjointBoundsWitness
