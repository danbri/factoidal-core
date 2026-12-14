/-
A sufficient test for some OWL 2 Direct Semantics consequences.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Tables 4, 6 and 10. Inputs are already parsed, resolved axiom closures.
Only named properties and individuals participate in the search. An
unsupported premise can be ignored. An unsupported goal fails the test.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.ObjectConsequences
open L4Factoidal.RDF Struct

private inductive Fact where
  | edge (p a b : WfIri)
  | reflexive (p : WfIri)
  | chain (p q r : WfIri)
  | trivial
  deriving DecidableEq

/-- Two normalisations. HasSelf on a named individual asserts a loop.
Transitivity is inclusion of a repeated two-step chain. -/
private def read : Axiom → Option Fact
  | .objectPropertyAssertion _ (.prop p) (.named a) (.named b) => some (.edge p a b)
  | .classAssertion _ (.hasSelf (.prop p)) (.named a) => some (.edge p a a)
  | .objectPropertyCharacteristic _ .reflexive (.prop p) => some (.reflexive p)
  | .objectPropertyCharacteristic _ .transitive (.prop p) => some (.chain p p p)
  | .subObjectPropertyOf _ (.chain [.prop p, .prop q]) (.prop r) => some (.chain p q r)
  | .declaration .. => some .trivial
  | _ => none

/-- One application of a property chain, joining the assertions on
the same middle individual. -/
private def composed (fs : List Fact) (r a b : WfIri) : Bool :=
  fs.any fun
    | .chain p q t => t == r && fs.any fun
      | .edge u i j => u == p && i == a && decide (Fact.edge q j b ∈ fs)
      | _ => false
    | _ => false

private def follows (fs : List Fact) (g : Fact) : Bool :=
  decide (g ∈ fs) || match g with
    | .trivial => true
    | .edge p a b =>
        (a == b && decide (Fact.reflexive p ∈ fs)) || composed fs p a b
    | _ => false

/-- A positive result certifies entailment. A negative result is inconclusive. -/
def check (xs ys : List Axiom) : Bool :=
  let fs := xs.filterMap read
  ys.all fun a => (read a).any (follows fs)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    (I : DS.Interpretation v Obj Data)

private def valid : Fact → Prop
  | .edge p a b => I.obj p (I.named a) (I.named b)
  | .reflexive p => ∀ x, I.obj p x x
  | .chain p q r => ∀ x y z, I.obj p x y → I.obj q y z → I.obj r x z
  | .trivial => True

private theorem read_iff {a : Axiom} {f : Fact} (h : read a = some f) :
    I.holds a ↔ valid I f := by
  unfold read at h
  split at h <;> cases h
  · rfl
  · rw [DS.Interpretation.holds, DS.Interpretation.expr]; rfl
  · rfl
  · rfl
  · change (∀ x z, I.chain [_, _] x z → _) ↔ _
    constructor
    · intro H x y z p q
      exact H x z ⟨y, p, (I.chain_one _ _ _).mpr q⟩
    · rintro H x z ⟨y, p, q⟩
      exact H x y z p ((I.chain_one _ _ _).mp q)
  · rfl

private theorem composed_sound {fs : List Fact} (ok : ∀ f ∈ fs, valid I f)
    {r a b : WfIri} (h : composed fs r a b = true) : valid I (.edge r a b) := by
  obtain ⟨f, hf, h⟩ := List.any_eq_true.mp h
  cases f <;>
    simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨rfl, g, hg, h⟩ := h
  cases g <;>
    simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, rfl⟩, right⟩ := h
  exact ok _ hf _ _ _ (ok _ hg) (ok _ right)

private theorem follows_sound {fs : List Fact} (ok : ∀ f ∈ fs, valid I f)
    {g : Fact} (h : follows fs g = true) : valid I g := by
  unfold follows at h
  rcases Bool.or_eq_true_iff.mp h with mem | h
  · exact ok _ (of_decide_eq_true mem)
  cases g with
  | trivial => trivial
  | edge p a b =>
    rcases Bool.or_eq_true_iff.mp h with loop | chain
    · obtain ⟨eq, mem⟩ := Bool.and_eq_true_iff.mp loop
      cases eq_of_beq eq
      exact ok _ (of_decide_eq_true mem) _
    · exact composed_sound I ok chain
  | _ => contradiction

/-- Use one assignment witnessing satisfaction of the premise for all
of the conclusion. This does not certify parsing or imports resolution. -/
theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v _ _).mpr
  intro o d J hx
  have ok : ∀ f ∈ xs.filterMap read, valid J f := by
    intro f hf
    obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp hf
    exact (read_iff J eq).mp (hx a ha)
  apply J.satisfies_model
  intro a ha
  have test := List.all_eq_true.mp h a ha
  cases eq : read a with
  | none => simp [eq] at test
  | some f =>
    apply (read_iff J eq).mpr
    exact follows_sound J ok (by simpa [eq] using test)

#print axioms sound

namespace Tests
private def p : ObjPropExpr := .prop ⟨"urn:p", rfl⟩
private def q : ObjPropExpr := .prop ⟨"urn:q", rfl⟩
private def r : ObjPropExpr := .prop ⟨"urn:r", rfl⟩
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .named ⟨"urn:b", rfl⟩
private def c : Individual := .named ⟨"urn:c", rfl⟩
private def edge := Axiom.objectPropertyAssertion []
private def self := Axiom.classAssertion [] (.hasSelf p) a
private def rule := Axiom.subObjectPropertyOf [] (.chain [p, q]) r
private def trans := Axiom.objectPropertyCharacteristic [] .transitive p

#guard check [.objectPropertyCharacteristic [] .reflexive p] [edge p a a, self]
#guard check [self] [edge p a a]
#guard check [edge p a a] [self]
#guard !check [edge p a b] [self]
#guard check [rule, edge q b c, edge p a b] [edge r a c]
#guard !check [rule, edge p a b, edge q c c] [edge r a c]
#guard !check [rule, edge q a b, edge p b c] [edge r a c]
#guard check [trans] [.subObjectPropertyOf [] (.chain [p, p]) p]
#guard !check [trans] [.subObjectPropertyOf [] (.chain [p, q]) p]
#guard check [] [.declaration [] .objectProperty ⟨"urn:r", rfl⟩]
#guard !check [self] [edge p a a, .negativeObjectPropertyAssertion [] p a a]
end Tests

end L4Factoidal.OWL.ObjectConsequences
