/-
One consequence of OWL 2 Direct Semantics Tables 4, 5 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Inputs enumerate resolved axiom closures. Evidence for A(x) can exclude
B(x) when the class names A and B are different operands of the same
disjointness axiom. The test considers named individuals only. Failure
to find evidence is inconclusive.
-/
import L4Factoidal.OWL.DirectGroupLaws

namespace L4Factoidal.OWL.ClassDisjointness
open L4Factoidal.RDF Struct

private def assertion : Axiom → Option (WfIri × WfIri)
  | .classAssertion _ (.cls c) (.named x) => some (c, x)
  | _ => none

private def group : Axiom → Option (List ClassExpr)
  | .disjointClasses _ cs | .disjointUnion _ _ cs => some cs
  | _ => none

private def contains (cs : List ClassExpr) (c : WfIri) : Bool :=
  cs.any fun
    | .cls d => d == c
    | _ => false

private def excludes (fs : List (WfIri × WfIri)) (gs : List (List ClassExpr))
    (b x : WfIri) : Bool :=
  fs.any fun (a, y) => y == x && a != b && gs.any fun cs => contains cs a && contains cs b

/-- Two positive assertions violate a common disjointness constraint. -/
def clash (xs : List Axiom) : Bool :=
  let fs := xs.filterMap assertion
  let gs := xs.filterMap group
  fs.any fun (b, x) => excludes fs gs b x

private def follows (fs : List (WfIri × WfIri)) (gs : List (List ClassExpr)) : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | .classAssertion _ (.complement (.cls b)) (.named x) => excludes fs gs b x
  | .classAssertion _ (.cls b) (.named x) => decide ((b, x) ∈ fs)
  | _ => false

/-- Every logical goal must have evidence. -/
def check (xs ys : List Axiom) : Bool :=
  ys.all (follows (xs.filterMap assertion) (xs.filterMap group))

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}

private theorem contains_mem {cs : List ClassExpr} {c : WfIri} (h : contains cs c = true) :
    ClassExpr.cls c ∈ cs := by
  obtain ⟨e, mem, ok⟩ := List.any_eq_true.mp h
  cases e <;> try contradiction
  cases eq_of_beq ok
  exact mem

private theorem positive (sat : I.Satisfies (fun a => a ∈ xs)) {c x : WfIri}
    (h : (c, x) ∈ xs.filterMap assertion) : I.expr (.cls c) (I.named x) := by
  obtain ⟨a, mem, ok⟩ := List.mem_filterMap.mp h
  unfold assertion at ok
  split at ok <;> cases ok
  exact sat _ mem

private theorem disjoint (sat : I.Satisfies (fun a => a ∈ xs)) {cs : List ClassExpr}
    (h : cs ∈ xs.filterMap group) : I.disjoint cs := by
  obtain ⟨a, mem, ok⟩ := List.mem_filterMap.mp h
  unfold group at ok
  split at ok <;> cases ok
  · exact sat _ mem
  · exact (sat _ mem).2

/-- Structural Specification §2.1 compares the class IRIs. Two written
occurrences of one class do not supply two distinct operands. -/
private theorem excludes_sound (sat : I.Satisfies (fun a => a ∈ xs)) {b x : WfIri}
    (h : excludes (xs.filterMap assertion) (xs.filterMap group) b x = true) :
    ¬ I.expr (.cls b) (I.named x) := by
  obtain ⟨⟨a, y⟩, mem, hit⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true] at hit
  obtain ⟨⟨rfl, different⟩, cs, hc, ha, hb⟩ := hit
  have distinct : Structural.classId (.cls a) ≠ Structural.classId (.cls b) := by
    intro eq
    exact different (Structural.ClassHead.cls.inj ((Structural.classId_eq_iff _ _).mp eq).1)
  exact I.disjoint_excludes (disjoint sat hc) (contains_mem ha) (contains_mem hb)
    distinct (positive sat mem)

theorem clash_sound (v : DS.Vocabulary D) {xs : List Axiom} (h : clash xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  rintro ⟨_, _, _, _, sat⟩
  obtain ⟨⟨b, x⟩, mem, hit⟩ := List.any_eq_true.mp h
  exact excludes_sound sat hit (positive sat mem)

theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v _ _).mpr
  intro o d J sat
  apply J.satisfies_model
  intro a mem
  have ok := List.all_eq_true.mp h a mem
  unfold follows at ok
  split at ok <;> try contradiction
  all_goals rw [DS.Interpretation.holds]
  all_goals try trivial
  · rw [DS.Interpretation.expr]
    exact excludes_sound sat ok
  · exact positive sat (of_decide_eq_true ok)

#print axioms clash_sound
#print axioms sound

namespace Tests
private def a : ClassExpr := .cls ⟨"urn:A", rfl⟩
private def b : ClassExpr := .cls ⟨"urn:B", rfl⟩
private def c : ClassExpr := .cls ⟨"urn:C", rfl⟩
private def x : Individual := .named ⟨"urn:x", rfl⟩
private def y : Individual := .named ⟨"urn:y", rfl⟩
private def fact := Axiom.classAssertion []
private def abc := Axiom.disjointClasses [] [c, b, a]
private def ab := Axiom.disjointClasses [] [a, b]

#guard clash [fact a x, abc, fact c x]
#guard clash [.disjointUnion [] ⟨"urn:D", rfl⟩ [b, a], fact a x, fact b x]
#guard !clash [ab, fact a x, fact b y]
#guard !clash [.disjointClasses [] [a, b, a], fact a x, fact a x]
#guard check [abc, fact a x] [fact (.complement b) x, fact a x, fact (.complement c) x]
#guard !check [ab, fact a x] [fact (.complement b) x, fact (.complement c) x]
#guard !check [abc, fact a x] [fact (.complement b) y]
#guard !check [abc, fact a x] [fact (.complement b) (.anon "urn:x")]
#guard !check [ab, .disjointClasses [] [b, c], fact a x] [fact (.complement c) x]
#guard !check [.disjointClasses [] [a, b, a], fact a x] [fact (.complement a) x]

end Tests
end L4Factoidal.OWL.ClassDisjointness
