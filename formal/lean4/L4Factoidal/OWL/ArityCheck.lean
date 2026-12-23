/-
Finite multiplicity checks for OWL 2 Structural Specification (2012).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
The exact target is Struct.Arity. The two ordered associations count
positions. Lower bounds on sets count distinct structural identities.
-/
import L4Factoidal.OWL.StructuralArity
import L4Factoidal.OWL.StructuralComparison
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.ArityCheck
open Struct Struct.Structural

variable {α β : Type}

/-- It suffices to find one operand distinct from the first. -/
private def two (same : α → α → Bool) : List α → Bool
  | [] => false
  | x :: xs => xs.any fun y => !same x y

private theorem two_iff (f : α → β) (same : α → α → Bool)
    (ok : ∀ x y, same x y = true ↔ f x = f y) (xs : List α) :
    two same xs = true ↔ ∃ x ∈ xs, ∃ y ∈ xs, f x ≠ f y := by
  cases xs with
  | nil => simp [two]
  | cons a xs =>
    simp only [two, List.any_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ok]
    constructor
    · rintro ⟨b, hb, diff⟩
      exact ⟨a, .head _, b, .tail _ hb, diff⟩
    · rintro ⟨x, hx, y, hy, diff⟩
      have pick (z) (hz : z ∈ a :: xs) (ne : f a ≠ f z) : ∃ b ∈ xs, f a ≠ f b := by
        rcases List.mem_cons.mp hz with rfl | h
        · exact (ne rfl).elim
        exact ⟨z, h, ne⟩
      by_cases h : f a = f x
      · exact pick y hy (fun e => diff (h.symm.trans e))
      · exact pick x hx h

private theorem one_images (f : α → β) (xs : List α) :
    Arity.One (images f xs) ↔ xs ≠ [] := by
  rw [← Arity.one_members_iff]
  constructor
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, x, hx, rfl⟩

/-- §7. Each enumerated range and datatype restriction must have at
least one member or facet pair respectively. -/
def range : DataRange → Bool
  | .intersection xs | .union xs => two sameRange xs && (xs.map fun r => range r).all id
  | .complement r => range r
  | .oneOf xs => !xs.isEmpty
  | .restriction _ xs => !xs.isEmpty
  | .datatype _ => true

theorem range_iff (r : DataRange) : range r = true ↔ Arity.range r := by
  induction r using range.induct with
  | case1 xs ih | case2 xs ih =>
    rw [Arity.range_iff]
    change (_ = true) ↔ Arity.Two (images rangeId xs) ∧ ∀ x ∈ xs, Arity.range x
    rw [range, Bool.and_eq_true, List.all_eq_true, Arity.two_images_iff,
      two_iff rangeId sameRange sameRange_iff]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, id_eq]
    exact and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun hx => ih x hx)
  | case3 _ ih =>
    rw [Arity.range_iff]
    simpa [range, rangeView, Arity.rangeRoot] using ih
  | _ =>
    rw [Arity.range_iff]
    simp [range, rangeView, Arity.rangeRoot, one_images]

private theorem optional_range (o : Option DataRange) :
    o.all range = true ↔ ∀ r ∈ o.map rangeId, Arity.rangeIdOk r := by
  cases o <;> simp [range_iff, Arity.range]

/-- §8. A coordinate list must have length one for the unary data
ranges of OWL 2. Qualified restrictions also check the filler. -/
def expr : ClassExpr → Bool
  | .intersection xs | .union xs => two sameClass xs && (xs.map fun c => expr c).all id
  | .complement c | .someValuesFrom _ c | .allValuesFrom _ c => expr c
  | .minCard _ _ (some c) | .maxCard _ _ (some c) | .exactCard _ _ (some c) => expr c
  | .oneOf xs => !xs.isEmpty
  | .dataSomeValuesFrom ps r | .dataAllValuesFrom ps r => ps.length == 1 && range r
  | .dataMinCard _ _ o | .dataMaxCard _ _ o | .dataExactCard _ _ o => o.all range
  | .cls _ | .hasValue .. | .hasSelf .. | .dataHasValue ..
  | .minCard _ _ none | .maxCard _ _ none | .exactCard _ _ none => true

theorem expr_iff (c : ClassExpr) : expr c = true ↔ Arity.expr c := by
  induction c using expr.induct with
  | case1 xs ih | case2 xs ih =>
    rw [Arity.expr_iff]
    change (_ = true) ↔ Arity.Two (images classId xs) ∧ ∀ x ∈ xs, Arity.expr x
    rw [expr, Bool.and_eq_true, List.all_eq_true, Arity.two_images_iff,
      two_iff classId sameClass sameClass_iff]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, id_eq]
    exact and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun hx => ih x hx)
  | case3 _ ih | case4 _ _ ih | case5 _ _ ih
  | case6 _ _ _ ih | case7 _ _ _ ih | case8 _ _ _ ih =>
    rw [Arity.expr_iff]
    simpa [expr, classView, Arity.exprRoot] using ih
  | _ =>
    rw [Arity.expr_iff]
    simp [expr, classView, Arity.exprRoot, optional_range, range_iff, Arity.range,
      Arity.one_members_iff]

local instance : DecidableEq Individual := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

local instance : DecidableEq ObjPropExpr := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

private def distinct [DecidableEq α] (xs : List α) : Bool :=
  two (fun x y => decide (x = y)) xs

private theorem distinct_iff [DecidableEq α] (xs : List α) :
    distinct xs = true ↔ Arity.Two (members xs) :=
  two_iff id _ (fun _ _ => decide_eq_true_iff) xs

/-- §§9–10. In particular a written chain of length one fails before
taking structural identities, and a key needs at least one property. -/
def valid (a : Axiom) : Bool :=
  match a with
  | .subClassOf _ c d => expr c && expr d
  | .equivalentClasses _ cs | .disjointClasses _ cs | .disjointUnion _ _ cs =>
    two sameClass cs && cs.all expr
  | .subObjectPropertyOf _ (.chain ps) _ => decide (2 ≤ ps.length)
  | .equivalentObjectProperties _ ps | .disjointObjectProperties _ ps => distinct ps
  | .equivalentDataProperties _ ps | .disjointDataProperties _ ps => distinct ps
  | .sameIndividual _ xs | .differentIndividuals _ xs => distinct xs
  | .objectPropertyDomain _ _ c | .objectPropertyRange _ _ c
  | .dataPropertyDomain _ _ c | .classAssertion _ c _ => expr c
  | .dataPropertyRange _ _ r | .datatypeDefinition _ _ r => range r
  | .hasKey _ c ps ds => expr c && (!ps.isEmpty || !ds.isEmpty)
  | .declaration .. | .subObjectPropertyOf _ (.single _) _ | .inverseObjectProperties ..
  | .objectPropertyCharacteristic .. | .subDataPropertyOf .. | .functionalDataProperty ..
  | .objectPropertyAssertion .. | .negativeObjectPropertyAssertion .. | .dataPropertyAssertion ..
  | .negativeDataPropertyAssertion .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true

theorem valid_iff (a : Axiom) : valid a = true ↔ Arity.axiom a := by
  cases a
  case subObjectPropertyOf anns sub sup =>
    cases sub with
    | single p => exact iff_of_true rfl ⟨trivial, Nat.le_refl _⟩
    | chain ps => rw [Arity.chain_iff, valid, decide_eq_true_eq]
  case hasKey => simp [valid, Arity.key_iff, expr_iff]
  all_goals
    simp [valid, Arity.axiom, Arity.axiomIdOk, axiomId, Arity.chainSyntax, expr_iff,
      range_iff, Arity.range, Arity.classGroup_images, Arity.expr, distinct_iff,
      two_iff classId sameClass sameClass_iff]

/-- Check the axioms written in this ontology. The document may be
empty. Its imports and its vocabulary are separate questions. -/
def check (o : Ontology) : Bool := o.axioms.all valid

theorem check_iff (o : Ontology) : check o = true ↔ Arity.ontology o.written := by
  simp [check, List.all_eq_true, valid_iff, Arity.ontology, Ontology.written]

#print axioms range_iff
#print axioms expr_iff
#print axioms valid_iff
#print axioms check_iff
end L4Factoidal.OWL.ArityCheck
