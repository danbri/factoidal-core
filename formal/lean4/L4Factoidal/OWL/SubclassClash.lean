/-
One-step subclass contradiction for OWL 2 Direct Semantics, Tables 4, 5 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Structural_Specification

The input presents a resolved, standardised-apart axiom closure. This
client compares expressions against the structural identities of §2.1.
Missing a contradiction here is inconclusive.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.DirectExpressionLaws

namespace L4Factoidal.OWL.SubclassClash
open L4Factoidal.RDF Struct Struct.Structural

local instance : DecidableEq Individual := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

local instance : DecidableEq ObjPropExpr := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

/-! ## Executing recursive structural comparison -/

variable {α β : Type}

local instance imageDec [DecidableEq β] (f : α → β) (xs ys : List α) :
    Decidable (images f xs = images f ys) := by
  exact decidable_of_iff
    ((∀ x ∈ xs, ∃ y ∈ ys, f x = f y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = f y)
    (image_eq_iff f (members xs) (members ys)).symm

local instance membersDec [DecidableEq α] (xs ys : List α) :
    Decidable (members xs = members ys) := by
  apply decidable_of_iff (xs ⊆ ys ∧ ys ⊆ xs)
  constructor
  · intro h
    exact funext fun a => propext ⟨fun hx => h.1 hx, fun hy => h.2 hy⟩
  · intro h
    exact ⟨fun {x} hx => (congrFun h x).mp hx, fun {x} hy => (congrFun h x).mpr hy⟩

section Compare
variable [SizeOf α] (v : α → View α β) (cs : α → List α)
    (head : ∀ a b, Decidable ((v a).label = (v b).label))
    (small : ∀ a x, x ∈ cs a → sizeOf x < sizeOf a)

/-- Match every child in each direction. The recursion decreases in
the first tree even for the reverse inclusion. -/
private def same (small : ∀ a x, x ∈ cs a → sizeOf x < sizeOf a) (a b : α) : Bool :=
  @decide _ (head a b) &&
    ((cs a).attach.all (fun x => (cs b).any (fun y => same small x.val y)) &&
     (cs b).all (fun y => (cs a).attach.any (fun x => same small x.val y)))
termination_by sizeOf a
decreasing_by all_goals exact small a _ x.property

private theorem same_iff (mem : ∀ a x, x ∈ cs a ↔ (v a).children x) (a b : α) :
    same v cs head small a b = true ↔ View.identity v a = View.identity v b := by
  rw [same, View.identity_eq_iff, image_eq_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨left, right⟩
    constructor
    · intro x hx
      have hc := (mem _ _).mpr hx
      obtain ⟨y, hy, hit⟩ := left ⟨x, hc⟩ (List.mem_attach ..)
      exact ⟨y, (mem _ _).mp hy, (same_iff mem x y).mp hit⟩
    · intro y hy
      obtain ⟨x, _, hit⟩ := right y ((mem _ _).mpr hy)
      exact ⟨x.val, (mem _ _).mp x.property, (same_iff mem x.val y).mp hit⟩
  · rintro ⟨left, right⟩
    constructor
    · intro x _
      obtain ⟨y, hy, eq⟩ := left _ ((mem a _).mp x.property)
      exact ⟨y, (mem _ _).mpr hy, (same_iff mem x.val y).mpr eq⟩
    · intro y hy
      obtain ⟨x, hx, eq⟩ := right y ((mem _ _).mp hy)
      have hc := (mem _ _).mpr hx
      exact ⟨⟨x, hc⟩, List.mem_attach .., (same_iff mem x y).mpr eq⟩
termination_by sizeOf a
decreasing_by all_goals first | exact small a _ hc | exact small a _ x.property

end Compare

private def ranges : DataRange → List DataRange
  | .intersection rs | .union rs => rs
  | .complement r => [r]
  | _ => []

private theorem range_mem (a x : DataRange) :
    x ∈ ranges a ↔ (rangeView a).children x := by
  cases a <;> simp [ranges, rangeView, members]

private theorem range_small (a x : DataRange) (h : x ∈ ranges a) : sizeOf x < sizeOf a := by
  cases a <;> simp [ranges] at h ⊢
  · have := List.sizeOf_lt_of_mem h
    omega
  · have := List.sizeOf_lt_of_mem h
    omega
  · subst x; omega

private def rangeHeads (a b : DataRange) :
    Decidable ((rangeView a).label = (rangeView b).label) := by
  cases a <;> cases b <;> simp [rangeView] <;> infer_instance

local instance rangeDec (a b : DataRange) : Decidable (rangeId a = rangeId b) :=
  decidable_of_iff _ (same_iff rangeView ranges rangeHeads range_small range_mem a b)

local instance optRangeDec (a b : Option DataRange) :
    Decidable (a.map rangeId = b.map rangeId) := by
  cases a <;> cases b <;> simp <;> infer_instance

private def classes : ClassExpr → List ClassExpr
  | .intersection cs | .union cs => cs
  | .complement c | .someValuesFrom _ c | .allValuesFrom _ c => [c]
  | .minCard _ _ c | .maxCard _ _ c | .exactCard _ _ c => c.toList
  | _ => []

private theorem class_mem (a x : ClassExpr) :
    x ∈ classes a ↔ (classView a).children x := by
  cases a <;> simp [classes, classView, members]

private theorem class_small (a x : ClassExpr) (h : x ∈ classes a) : sizeOf x < sizeOf a := by
  cases a <;> simp [classes] at h ⊢
  all_goals first
    | (have := List.sizeOf_lt_of_mem h; omega)
    | (subst x; omega)
    | (subst_vars; simp; omega)

private def classHeads (a b : ClassExpr) :
    Decidable ((classView a).label = (classView b).label) := by
  cases a <;> cases b <;> simp [classView] <;> infer_instance

def sameClass : ClassExpr → ClassExpr → Bool := same classView classes classHeads class_small

theorem sameClass_iff (a b : ClassExpr) : sameClass a b = true ↔ classId a = classId b :=
  same_iff classView classes classHeads class_small class_mem a b

/-! ## The contradiction -/

private def fact : Axiom → Option (ClassExpr × Individual)
  | .classAssertion _ c i => some (c, i)
  | _ => none

private def sub : Axiom → Option (ClassExpr × ClassExpr)
  | .subClassOf _ c d => some (c, d)
  | _ => none

/-- Look for C(i), C ⊑ D and ¬D(i). The class expressions may
contain any of the constructors of the structural syntax. -/
def check (xs : List Axiom) : Bool :=
  let fs := xs.filterMap fact
  (xs.filterMap sub).any fun (c,d) =>
    fs.any fun (a,i) => sameClass a c &&
      fs.any fun (b,j) => i == j && sameClass b (.complement d)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}

private theorem asserted (sat : I.Satisfies (fun a => a ∈ xs)) {c e : ClassExpr} {i : Individual}
    (h : (c, i) ∈ xs.filterMap fact) (eq : sameClass c e = true) :
    I.expr e (I.individual i) := by
  rw [← I.expr_congr ((sameClass_iff _ _).mp eq)]
  obtain ⟨a, ha, hit⟩ := List.mem_filterMap.mp h
  unfold fact at hit
  split at hit <;> cases hit
  exact sat _ ha

private theorem included (sat : I.Satisfies (fun a => a ∈ xs)) {c d : ClassExpr}
    (h : (c, d) ∈ xs.filterMap sub) : ∀ x, I.expr c x → I.expr d x := by
  obtain ⟨a, ha, hit⟩ := List.mem_filterMap.mp h
  unfold sub at hit
  split at hit <;> cases hit
  exact sat _ ha

/-- This conclusion does not depend on a particular choice of value
spaces, lexical mappings or individual denotations. -/
theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  rintro ⟨_, _, _, I, sat⟩
  obtain ⟨⟨c,d⟩, rule, hit⟩ := List.any_eq_true.mp h
  obtain ⟨⟨a,i⟩, pos, rest⟩ := List.any_eq_true.mp hit
  obtain ⟨eq, rest⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨⟨b,j⟩, neg, last⟩ := List.any_eq_true.mp rest
  obtain ⟨sameName, ne⟩ := Bool.and_eq_true_iff.mp last
  have denied := asserted sat neg ne
  rw [DS.Interpretation.expr, ← beq_iff_eq.mp sameName] at denied
  exact denied (included sat rule _ (asserted sat pos eq))

#print axioms sameClass_iff
#print axioms sound

section Controls

private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def a := ClassExpr.cls ⟨"urn:A", rfl⟩
private def b := ClassExpr.cls ⟨"urn:B", rfl⟩
private def i := Individual.named ⟨"urn:i", rfl⟩
private def j := Individual.named ⟨"urn:j", rfl⟩
private def lit (s : String) : WfLiteral := ⟨⟨s, xsdInteger, none, none⟩, rfl⟩
private def value (s : String) := ClassExpr.dataHasValue p (lit s)
private def asserts := Axiom.classAssertion []
private def implies := Axiom.subClassOf []

#guard check [implies (value "18") a, asserts (value "18") i, asserts (.complement a) i]
-- Lexical forms, even those denoting the same integer, need not match.
#guard !check [implies (value "18") a, asserts (value "018") i, asserts (.complement a) i]
#guard !check [implies a b, asserts a i, asserts (.complement b) j]
#guard !check [implies a b, asserts a i, asserts (.complement b) (.anon "urn:i")]
#guard !check [implies a b, asserts b i, asserts (.complement a) i]
#guard check [asserts (.complement (.oneOf [j,i])) i,
  implies (.someValuesFrom (.inverse p) (.intersection [a,b])) (.oneOf [i,j]),
  asserts (.someValuesFrom (.inverse p) (.intersection [b,a])) i]
#guard sameClass (.union [a,b,a]) (.union [b,a])
#guard !sameClass (.union [a,b]) (.intersection [a,b])
#guard !sameClass (.maxCard 1 (.prop p) none) (.maxCard 1 (.prop p) (some a))
#guard sameClass (.dataMinCard 1 p (some (.oneOf [lit "1", lit "2"])))
  (.dataMinCard 1 p (some (.oneOf [lit "2", lit "1"])))
-- Data property tuples, unlike the operands of an intersection, are ordered.
#guard !sameClass (.dataAllValuesFrom [p,q] (.datatype xsdInteger))
  (.dataAllValuesFrom [q,p] (.datatype xsdInteger))
#guard sameClass (.dataHasValue p ⟨⟨"chat", rdfLangString, some "fr", none⟩, rfl⟩)
  (.dataHasValue p ⟨⟨"chat@fr", DS.rdfPlainLiteral, none, none⟩, rfl⟩)

end Controls
end L4Factoidal.OWL.SubclassClash
