/-
OWL 2 Direct Semantics, second edition, Tables 5, 6 and 10, §§2.4–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A sufficient entailment test on already scoped axiom closures. Use
named subclass, subproperty and equivalence links and named individuals. Other
premises may entail further conclusions outside this test.
-/
import L4Factoidal.OWL.DirectConsequences
import L4Factoidal.OWL.MappingReach

namespace L4Factoidal.OWL.Mapping.Inheritance
open L4Factoidal.RDF Struct

private def name : ClassExpr → Option WfIri
  | .cls a => some a
  | _ => none

-- Table 5 quantifies over every pair of operands. An additional
-- compound operand leaves the links between named classes intact.
private def pairs (ns : List WfIri) : List (WfIri × WfIri) :=
  ns.flatMap fun x => ns.map (x, ·)

private def edges : Axiom → List (WfIri × WfIri)
  | .subClassOf _ (.cls a) (.cls b) => [(a, b)]
  | .equivalentClasses _ cs => pairs (cs.filterMap name)
  | _ => []

private theorem mem_names (cs : List ClassExpr) (a : WfIri) :
    a ∈ cs.filterMap name ↔ ClassExpr.cls a ∈ cs := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, eq⟩
    unfold name at eq
    split at eq <;> simp at eq
    subst a
    exact hx
  · exact fun h => ⟨_, h, rfl⟩

private theorem mem_pairs (cs : List WfIri) (a b : WfIri) :
    (a, b) ∈ pairs cs ↔ a ∈ cs ∧ b ∈ cs := by
  simp only [pairs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, hx, y, hy, eq⟩
    cases eq
    exact ⟨hx, hy⟩
  · exact fun ⟨ha, hb⟩ => ⟨a, ha, b, hb, rfl⟩

private def outgoing (es : List (WfIri × WfIri)) (a : WfIri) : List WfIri :=
  (es.filter fun p => p.1 == a).map Prod.snd

private theorem mem_outgoing (es : List (WfIri × WfIri)) (a b : WfIri) :
    b ∈ outgoing es a ↔ (a, b) ∈ es := by
  simp only [outgoing, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨h, rfl⟩, rfl⟩
    exact h
  · exact fun h => ⟨(a,b), ⟨h,rfl⟩,rfl⟩

private theorem mem_edges (xs : List Axiom) (a b : WfIri) :
    (a, b) ∈ xs.flatMap edges ↔
      (∃ anns, Axiom.subClassOf anns (.cls a) (.cls b) ∈ xs) ∨
      ∃ anns cs, Axiom.equivalentClasses anns cs ∈ xs ∧
        ClassExpr.cls a ∈ cs ∧ ClassExpr.cls b ∈ cs := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, mem, h⟩
    unfold edges at h
    split at h
    · cases List.mem_singleton.mp h
      exact .inl ⟨_, mem⟩
    · exact .inr ⟨_, _, mem, by simpa only [mem_pairs,mem_names] using h⟩
    · contradiction
  · rintro (⟨anns, h⟩ | ⟨anns, cs, h, hcs⟩)
    · exact ⟨_, h, List.mem_singleton_self _⟩
    · exact ⟨_, h, by simp only [edges,mem_pairs,mem_names]; exact hcs⟩

-- The start and all edge targets cover every reachable name, so a
-- cycle or repeated premise cannot exhaust the traversal budget.
private def reachable (es : List (WfIri × WfIri)) (a : WfIri) :
    {ys : List WfIri // ∀ i, i ∈ ys ↔ Imports.Closure (fun x y => y ∈ outgoing es x) a i} :=
  (Reach.closure (outgoing es) (es.length + 1) a).get (by
    apply (Reach.closure_iff ..).mpr
    refine ⟨a :: es.map Prod.snd, by simp, ?_⟩
    intro i hi
    cases hi with
    | self => exact List.mem_cons_self ..
    | @step x _ _ h =>
      exact List.mem_cons_of_mem a (List.mem_map.mpr ⟨(x,i), (mem_outgoing ..).mp h, rfl⟩))

/-- Named subclass reachability, including the zero-edge path. -/
def path (xs : List Axiom) (a b : WfIri) : Bool :=
  (reachable (xs.flatMap edges) a).val.contains b

theorem path_iff (xs : List Axiom) (a b : WfIri) :
    path xs a b = true ↔ Imports.Closure
      (fun x y => (∃ anns, Axiom.subClassOf anns (.cls x) (.cls y) ∈ xs) ∨
        ∃ anns cs, Axiom.equivalentClasses anns cs ∈ xs ∧
          ClassExpr.cls x ∈ cs ∧ ClassExpr.cls y ∈ cs) a b := by
  rw [path, List.contains_iff_mem, (reachable _ _).property b]
  simp only [mem_outgoing, mem_edges]

private def included (xs : List Axiom) : ClassExpr → ClassExpr → Bool
  | .cls a, .cls b => path xs a b
  | _, _ => false

private def supports (xs : List Axiom) (i b : WfIri) : Axiom → Bool
  | .classAssertion _ (.cls a) (.named j) => j == i && path xs a b
  | _ => false

-- The object property relation is independent of the class relation
-- even when the same IRI denotes both a property and a class.
private def propName : ObjPropExpr → Option WfIri
  | .prop p => some p
  | _ => none

private def propEdges : Axiom → List (WfIri × WfIri)
  | .subObjectPropertyOf _ (.single (.prop p)) (.prop q) => [(p,q)]
  | .equivalentObjectProperties _ ps => pairs (ps.filterMap propName)
  | _ => []

private def propPath (xs : List Axiom) (p q : WfIri) : Bool :=
  (reachable (xs.flatMap propEdges) p).val.contains q

private def subProp (xs : List Axiom) : ObjPropExpr → ObjPropExpr → Bool
  | .prop p, .prop q => propPath xs p q
  | _, _ => false

private def related (xs : List Axiom) (i j q : WfIri) : Axiom → Bool
  | .objectPropertyAssertion _ (.prop p) (.named x) (.named y) =>
    x == i && y == j && propPath xs p q
  | _ => false

private def proves (xs : List Axiom) : Axiom → Bool
  | .subClassOf _ a b => included xs a b
  | .equivalentClasses _ cs => cs.all fun a => cs.all fun b => included xs a b
  | .classAssertion _ (.cls b) (.named i) => xs.any (supports xs i b)
  | .subObjectPropertyOf _ (.single p) q => subProp xs p q
  | .equivalentObjectProperties _ ps => ps.all fun p => ps.all fun q => subProp xs p q
  | .objectPropertyAssertion _ (.prop q) (.named i) (.named j) => xs.any (related xs i j q)
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

/-- Failure leaves entailment undecided. Declaration and annotation
goals have no Direct Semantics truth conditions (§1). -/
def check (xs ys : List Axiom) : Bool := ys.all (proves xs)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
  {xs : List Axiom} {I : DS.Interpretation v Obj Data}

theorem path_sound (v : DS.Vocabulary D) {a b : WfIri} (h : path xs a b = true) :
    DS.Subsumed v (fun q => q ∈ xs) (.cls a) (.cls b) := by
  rw [path_iff] at h
  induction h with
  | self => exact DS.Subsumed.refl v _ _
  | step _ link ih =>
    apply ih.trans
    rcases link with ⟨anns, sub⟩ | ⟨anns, cs, eqv, hp, hq⟩
    · exact DS.Subsumed.named sub
    · exact DS.Subsumed.of_equivalent eqv hp hq

private theorem included_sound (v : DS.Vocabulary D) {a b : ClassExpr}
    (h : included xs a b = true) : DS.Subsumed v (fun q => q ∈ xs) a b := by
  unfold included at h
  split at h
  · exact path_sound v h
  · contradiction

private theorem propPath_sound (v : DS.Vocabulary D) {p q : WfIri} (h : propPath xs p q = true) :
    DS.SubProperty v (fun a => a ∈ xs) (.prop p) (.prop q) := by
  have named {ps : List ObjPropExpr} {x : WfIri} (m : x ∈ ps.filterMap propName) :
      ObjPropExpr.prop x ∈ ps := by
    obtain ⟨e,mem,eq⟩ := List.mem_filterMap.mp m
    cases e <;> simp [propName] at eq
    subst x
    exact mem
  rw [propPath,List.contains_iff_mem,(reachable _ _).property q] at h
  induction h with
  | self => exact DS.SubProperty.refl v _ _
  | step _ link ih =>
    apply ih.trans
    obtain ⟨x, mem, edge⟩ := List.mem_flatMap.mp ((mem_outgoing ..).mp link)
    unfold propEdges at edge
    split at edge
    · cases List.mem_singleton.mp edge
      exact DS.SubProperty.of_axiom mem
    · obtain ⟨a,b⟩ := (mem_pairs ..).mp edge
      exact DS.SubProperty.of_equivalent mem (named a) (named b)
    · contradiction

private theorem subProp_sound (v : DS.Vocabulary D) {p q : ObjPropExpr}
    (h : subProp xs p q = true) : DS.SubProperty v (fun a => a ∈ xs) p q := by
  unfold subProp at h
  split at h
  · exact propPath_sound v h
  · contradiction

private theorem proves_sound (model : I.Model fun a => a ∈ xs)
    {goal : Axiom} (h : proves xs goal = true) : I.holds goal := by
  unfold proves at h
  split at h
  · exact included_sound v h _ _ I model
  · intro a ha b hb x
    have sub u hu w hw := included_sound v (List.all_eq_true.mp
      (List.all_eq_true.mp h u hu) w hw) _ _ I model x
    exact ⟨sub a ha b hb, sub b hb a ha⟩
  · obtain ⟨seed, mem, ok⟩ := List.any_eq_true.mp h
    unfold supports at ok
    split at ok <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at ok
    obtain ⟨rfl, hp⟩ := ok
    exact (DS.IsInstance.named mem).subsumed (path_sound v hp) _ _ I model
  · exact (I.holds_sub_single ..).mpr (subProp_sound v h _ _ I model)
  · intro p hp q hq x y
    have sub u hu w hw := subProp_sound v (List.all_eq_true.mp
      (List.all_eq_true.mp h u hu) w hw) _ _ I model x y
    exact ⟨sub p hp q hq, sub q hq p hp⟩
  · obtain ⟨seed, mem, ok⟩ := List.any_eq_true.mp h
    unfold related at ok
    split at ok <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at ok
    obtain ⟨⟨rfl,rfl⟩, hp⟩ := ok
    exact (propPath_sound v hp).assertion mem model
  all_goals first | exact True.intro | contradiction

theorem sound {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  intro Obj Data I model
  exact I.satisfies_model fun a mem => proves_sound model (List.all_eq_true.mp h a mem)

#print axioms path_iff
#print axioms path_sound
#print axioms sound

end L4Factoidal.OWL.Mapping.Inheritance
