/-
A bounded sufficient test for empty classes under OWL 2 Direct Semantics.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A path through required inverse-functional edges transfers every finite
lower bound. A separate union axiom supplies actual class inclusions.
If a finite branch exhausts the union, a disjoint branch must be empty.
An empty class yields inconsistency only with evidence of an instance.
-/
import L4Factoidal.OWL.DirectFiniteInclusion
import L4Factoidal.OWL.StructuralComparison

namespace L4Factoidal.OWL.FiniteInclusionClash
open L4Factoidal.RDF Struct Struct.Structural

local instance : DecidableEq ObjPropExpr := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

private abbrev Inclusion := ClassExpr × ClassExpr
private abbrev Edge := WfIri × WfIri

def maxAxioms : Nat := 128
def maxOperands : Nat := 8
def maxDepth : Nat := 4

private def inclusions : Axiom → List Inclusion
  | .subClassOf _ a b => [(a,b)]
  | .equivalentClasses _ [a,b] => [(a,b),(b,a)]
  | _ => []

private def given (p : ObjPropExpr) : Axiom → Bool
  | .objectPropertyCharacteristic _ .inverseFunctional q => decide (p = q)
  | _ => false

-- These edges transfer cardinality bounds. They need not transfer
-- membership of a particular object.
private def edge (xs : List Axiom) : Inclusion → Option Edge
  | (.cls a,.someValuesFrom p (.cls b)) => if xs.any (given p) then some (a,b) else none
  | (.cls a,.cls b) => some (a,b)
  | _ => none

private def predecessors (edges : List Edge) : Nat → List WfIri → List WfIri
  | 0, seeds => seeds
  | n+1, seeds =>
    let known := predecessors edges n seeds
    (known ++ edges.filterMap fun (a,b) => if b ∈ known then some a else none).eraseDups

private def enumerated : ClassExpr → Bool
  | .oneOf .. => true
  | _ => false

private def membersOf : ClassExpr → List Individual
  | .oneOf is => is
  | _ => []

private def bound : Inclusion → Option WfIri
  | (.cls a,.oneOf _) => some a
  | (.cls a,.union cs) => if cs.all enumerated then some a else none
  | _ => none

private def named : ClassExpr → Option WfIri
  | .cls a => some a
  | _ => none

private def apart (b c : WfIri) : Axiom → Bool
  | .disjointClasses _ cs =>
    let ns := cs.filterMap named
    !sameClass (.cls b) (.cls c) && ns.contains b && ns.contains c
  | _ => false

private def excluded (xs : List Axiom) (edges : List Edge) (finite : List WfIri) :
    Inclusion → List WfIri
  | (.union cs,.cls u) =>
    if cs.length ≤ maxOperands then
      let ns := cs.filterMap named
      ns.flatMap fun b =>
        if b ∈ finite ∧ u ∈ predecessors edges maxDepth [b] then
          ns.filter fun c => xs.any (apart b c)
        else []
    else []
  | _ => []

private def applicable (xs : List Axiom) : Bool :=
  xs.length ≤ maxAxioms &&
    (xs.any fun | .objectPropertyCharacteristic _ .inverseFunctional _ => true | _ => false) &&
    (xs.any fun | .disjointClasses .. => true | _ => false)

/-- An under-approximation of the unsatisfiable named classes.
Search at most four steps for each transfer. -/
def emptyClasses (xs : List Axiom) : List WfIri :=
  if applicable xs then
    let pairs := xs.flatMap inclusions
    let edges := pairs.filterMap (edge xs)
    let finite := predecessors edges maxDepth (pairs.filterMap bound)
    let empty := pairs.flatMap (excluded xs edges finite)
    predecessors edges maxDepth empty.eraseDups
  else []

private def inhabited : Inclusion → Option WfIri
  | (.oneOf (_ :: _),.cls c) => some c
  | _ => none

private def goal (empty : List WfIri) : Axiom → Bool
  | .subClassOf _ (.cls c) _ => empty.contains c
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

def checkEntails (xs ys : List Axiom) : Bool :=
  ys.all (goal (emptyClasses xs))

def check (xs : List Axiom) : Bool :=
  let empty := emptyClasses xs
  !empty.isEmpty && ((xs.flatMap inclusions).filterMap inhabited).any (empty.contains ·)

/-! ## Verification -/

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}
    {a b c : WfIri} {p : ObjPropExpr} {cs : List ClassExpr}
    (sat : I.Satisfies fun a => a ∈ xs)

private theorem named_sound (ha : a ∈ cs.filterMap named) : ClassExpr.cls a ∈ cs := by
  obtain ⟨d,hd,hit⟩ := List.mem_filterMap.mp ha
  unfold named at hit
  split at hit <;> cases hit
  exact hd

include sat

private theorem inclusion_sound {q : Inclusion} (h : q ∈ xs.flatMap inclusions) :
    ∀ x, I.expr q.1 x → I.expr q.2 x := by
  obtain ⟨ax,ha,mem⟩ := List.mem_flatMap.mp h
  unfold inclusions at mem
  split at mem
  · cases List.mem_singleton.mp mem
    exact sat _ ha
  · rcases List.mem_cons.mp mem with rfl | other
    · exact fun x => (sat _ ha _ (by simp) _ (by simp) x).mp
    · cases List.mem_singleton.mp other
      exact fun x => (sat _ ha _ (by simp) _ (by simp) x).mp
  · contradiction

private theorem given_sound (ok : xs.any (given p) = true) :
    I.characteristic .inverseFunctional p := by
  obtain ⟨ax,ha,hit⟩ := List.any_eq_true.mp ok
  unfold given at hit
  split at hit <;> try contradiction
  cases of_decide_eq_true hit
  exact sat _ ha

private theorem edge_sound {e : Edge}
    (h : e ∈ (xs.flatMap inclusions).filterMap (edge xs)) :
    Direct.PreservesBounds (I.expr (.cls e.1)) (I.expr (.cls e.2)) := by
  obtain ⟨q,hq,hit⟩ := List.mem_filterMap.mp h
  unfold edge at hit
  split at hit
  · split at hit <;> cases hit
    exact I.preservesBounds_of_inverseFunctional (inclusion_sound sat hq) (given_sound sat ‹_›)
  · cases hit
    exact Direct.PreservesBounds.of_subset (inclusion_sound sat hq)
  · contradiction

private theorem predecessors_sound {seeds : List WfIri} {n : Nat}
    (h : a ∈ predecessors ((xs.flatMap inclusions).filterMap (edge xs)) n seeds) :
    ∃ b ∈ seeds, Direct.PreservesBounds (I.expr (.cls a)) (I.expr (.cls b)) := by
  induction n generalizing a with
  | zero => exact ⟨a,h,fun _ => id⟩
  | succ n ih =>
    rw [predecessors] at h
    rcases List.mem_append.mp (List.mem_eraseDups.mp h) with old | new
    · exact ih old
    obtain ⟨⟨s,t⟩,he,hit⟩ := List.mem_filterMap.mp new
    dsimp only at hit
    split at hit <;> cases hit
    obtain ⟨b,hb,pre⟩ := ih (a := t) ‹_›
    exact ⟨b,hb,(edge_sound sat he).trans pre⟩

private theorem bound_sound (h : a ∈ (xs.flatMap inclusions).filterMap bound) :
    Direct.FiniteBound (I.expr (.cls a)) := by
  obtain ⟨q,hq,hit⟩ := List.mem_filterMap.mp h
  unfold bound at hit
  split at hit
  · cases hit
    exact I.finite_of_enumeration _ (inclusion_sound sat hq)
  · rename_i name ds
    split at hit <;> cases hit
    rename_i all
    apply I.finite_of_enumeration (ds.flatMap membersOf)
    intro x hx
    have mem : I.expr (.union ds) x := inclusion_sound sat hq x hx
    simp only [DS.Interpretation.expr] at mem ⊢
    obtain ⟨d,hd,dx⟩ := mem
    have en := List.all_eq_true.mp all d hd
    unfold enumerated at en
    split at en <;> try contradiction
    rw [DS.Interpretation.expr] at dx
    obtain ⟨i,hi,eq⟩ := dx
    exact ⟨i,List.mem_flatMap.mpr ⟨_,hd,hi⟩,eq⟩
  · contradiction

private theorem apart_sound (ok : xs.any (apart b c) = true) :
    ∀ x, I.expr (.cls b) x → I.expr (.cls c) x → False := by
  obtain ⟨ax,ha,hit⟩ := List.any_eq_true.mp ok
  unfold apart at hit
  split at hit <;> try contradiction
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,sameClass_iff,
    List.contains_iff_mem] at hit
  obtain ⟨⟨ne,hb⟩,hc⟩ := hit
  exact fun x bx cx => sat _ ha _ (named_sound hb) _ (named_sound hc) ne x ⟨bx,cx⟩

private theorem excluded_sound
    (h : c ∈ (xs.flatMap inclusions).flatMap
      (excluded xs ((xs.flatMap inclusions).filterMap (edge xs))
        (predecessors ((xs.flatMap inclusions).filterMap (edge xs)) maxDepth
          ((xs.flatMap inclusions).filterMap bound)))) :
    ∀ x, ¬ I.expr (.cls c) x := by
  obtain ⟨q,hq,hit⟩ := List.mem_flatMap.mp h
  unfold excluded at hit
  split at hit <;> try contradiction
  rename_i ds u
  split at hit <;> try contradiction
  obtain ⟨b,hb,step⟩ := List.mem_flatMap.mp hit
  split at step <;> try contradiction
  rename_i ok
  obtain ⟨hc,apart⟩ := List.mem_filter.mp step
  obtain ⟨t,ht,f⟩ := predecessors_sound sat ok.1
  obtain ⟨s,hs,g⟩ := predecessors_sound sat ok.2
  cases List.mem_singleton.mp hs
  have sub (a : WfIri) (ha : a ∈ ds.filterMap named) :
      ∀ x, I.expr (.cls a) x → I.expr (.cls u) x := by
    intro x hx
    apply inclusion_sound sat hq x
    change I.expr (.union ds) x
    rw [DS.Interpretation.expr]
    exact ⟨_,named_sound ha,hx⟩
  exact g.disjoint_empty (f.finite (bound_sound sat ht)) (sub b hb) (sub c hc)
    (apart_sound sat apart)

theorem emptyClasses_sound (h : c ∈ emptyClasses xs) :
    ∀ x, ¬ I.expr (.cls c) x := by
  unfold emptyClasses at h
  split at h <;> try contradiction
  obtain ⟨b,hb,g⟩ := predecessors_sound sat h
  exact g.empty (excluded_sound sat (List.mem_eraseDups.mp hb))

private theorem inhabited_sound
    (h : c ∈ (xs.flatMap inclusions).filterMap inhabited) : ∃ x, I.expr (.cls c) x := by
  obtain ⟨q,hq,hit⟩ := List.mem_filterMap.mp h
  unfold inhabited at hit
  split at hit <;> cases hit
  rename_i i rest
  refine ⟨I.individual i,inclusion_sound sat hq _ ?_⟩
  change I.expr (.oneOf (i :: rest)) _
  rw [DS.Interpretation.expr]
  exact ⟨i,by simp,rfl⟩

private theorem goal_sound {ax : Axiom} (ok : goal (emptyClasses xs) ax = true) :
    I.holds ax := by
  unfold goal at ok
  split at ok
  · exact fun x hx => (emptyClasses_sound sat (List.contains_iff_mem.mp ok) x hx).elim
  all_goals first | exact True.intro | contradiction

omit sat in
theorem entails_sound (v : DS.Vocabulary D) {xs ys : List Axiom}
    (h : checkEntails xs ys = true) : DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v ..).mpr
  intro o d J premise
  exact J.satisfies_model fun a mem => goal_sound premise (List.all_eq_true.mp h a mem)

omit sat in
theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  intro model
  obtain ⟨o,w,J,holds⟩ := (DS.satisfiable_iff_satisfied v _).mp model
  obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  obtain ⟨x,hx⟩ := inhabited_sound holds ha
  exact emptyClasses_sound holds (List.contains_iff_mem.mp hit) x hx

#print axioms emptyClasses_sound
#print axioms entails_sound
#print axioms sound

end L4Factoidal.OWL.FiniteInclusionClash
