/-
OWL 2 Profiles (2009 and 2012), §§2.2.5, 3.2.5, 4.2.5, 6.1–6.3.
https://www.w3.org/TR/2009/REC-owl2-profiles-20091027/
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/

Both RL presentations print no "|" between AsymmetricObjectProperty
and TransitiveObjectProperty. Compare the printed sequence with the
separate alternatives used by the structural reading. This is a
question about the text, not a switch offered by the Recommendation.
The 2009 RL grammar also defines a production for ReflexiveObjectProperty
which is unreachable from ObjectPropertyAxiom. The 2012 edition removes it.
-/
import L4Factoidal.OWL.ProfileConditions
import L4Factoidal.OWL.ToolConformance

namespace L4Factoidal.OWL.Profiles.Characteristics
open Struct Conformance

inductive Reading where
  | printed | alternatives
  deriving DecidableEq

/-- Presence of the individual definition in the full grammar, §6.
QL uses the production list, even for the irreflexivity feature
mentioned in the overview. -/
def Defined (e : OWL2Reference) : Profile → ObjPropChar → Prop
  | .el, c => c = .reflexive ∨ c = .transitive
  | .ql, c => c = .reflexive ∨ c = .symmetric ∨ c = .asymmetric
  | .rl, c => c ≠ .reflexive ∨ e.edition = .owl2009

/-- Only the characteristic alternatives of ObjectPropertyAxiom.
A list here is an ordered sequence of nonterminals within *one*
production. It does not represent a collection of ontology axioms. -/
def Branch (m : Reading) : Profile → List ObjPropChar → Prop
  | .el, xs => xs = [.reflexive] ∨ xs = [.transitive]
  | .ql, xs => xs = [.reflexive] ∨ xs = [.symmetric] ∨ xs = [.asymmetric]
  | .rl, xs => xs = [.functional] ∨ xs = [.inverseFunctional] ∨
      xs = [.irreflexive] ∨ xs = [.symmetric] ∨
      match m with
      | .printed => xs = [.asymmetric,.transitive]
      | .alternatives => xs = [.asymmetric] ∨ xs = [.transitive]

def Expansion (e : OWL2Reference) (m : Reading) (r : Profile) (xs : List ObjPropChar) : Prop :=
  Branch m r xs ∧ ∀ c ∈ xs, Defined e r c

/-- Reachability.
Says: the extra definition in the first edition adds no expansion.
Does not say: all OWL 2 productions agree between editions. -/
theorem expansion_iff (e : OWL2Reference) (m : Reading) (r : Profile) (xs : List ObjPropChar) :
    Expansion e m r xs ↔ Branch m r xs := by
  refine ⟨And.left, fun h => ⟨h,?_⟩⟩
  cases r <;> cases m <;> simp only [Branch] at h
  · rcases h with rfl | rfl <;> simp [Defined]
  · rcases h with rfl | rfl <;> simp [Defined]
  · rcases h with rfl | rfl | rfl <;> simp [Defined]
  · rcases h with rfl | rfl | rfl <;> simp [Defined]
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [Defined]
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Defined]

theorem unused_reflexive (e : OWL2Reference) (m : Reading) :
    (Defined e .rl .reflexive ↔ e.edition = .owl2009) ∧
    (∀ xs, Expansion e m .rl xs → ObjPropChar.reflexive ∉ xs) := by
  refine ⟨by simp [Defined],?_⟩
  intro xs ok
  have h := (expansion_iff ..).mp ok
  cases m <;> simp only [Branch] at h
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Exact effect of the missing separator on individual productions.
This does not decide whether a stream of adjacent axioms can be grouped
in a different way. -/
theorem printed_single (e : OWL2Reference) (r : Profile) (c : ObjPropChar) :
    Expansion e .printed r [c] ↔ Expansion e .alternatives r [c] ∧
      (r = .rl → c ≠ .asymmetric ∧ c ≠ .transitive) := by
  cases r <;> cases c <;> simp [expansion_iff,Branch]

theorem printed_pair (e : OWL2Reference) (m : Reading) (r : Profile) (a b : ObjPropChar) :
    Expansion e m r [a,b] ↔ r = .rl ∧ m = .printed ∧ a = .asymmetric ∧ b = .transitive := by
  cases r <;> cases m <;> simp [expansion_iff,Branch]

/-- Operand restrictions. EL excludes inverses. RL also checks the
predefined property vocabulary. -/
def Operand : Profile → ObjPropExpr → Prop
  | .el, p => NamedProp p
  | .ql, _ => True
  | .rl, p => RL.OPE p

private theorem ql {anns c p} :
    QL.AxiomOk (.objectPropertyCharacteristic anns c p) ↔ QL.Characteristic c := by
  refine ⟨?_,fun h => .objectPropertyCharacteristic h⟩
  intro h
  cases h with
  | objectPropertyCharacteristic ok => exact ok

private theorem rl {anns c p} :
    RL.AxiomOk (.objectPropertyCharacteristic anns c p) ↔ c ≠ .reflexive ∧ RL.OPE p := by
  refine ⟨?_,fun h => .objectPropertyCharacteristic h.1 h.2⟩
  intro h
  cases h with
  | objectPropertyCharacteristic ok prop => exact ⟨ok,prop⟩

/-- Correspondence to the structural grammar.
Says: with separate alternatives, either edition's characteristic
production and operand test give precisely the existing local check.
Does not say: annotations, DL restrictions or complete profile
membership have been established for the surrounding ontology. -/
theorem grammar_iff (e : OWL2Reference) (r : Profile) (anns : List Annotation)
    (c : ObjPropChar) (p : ObjPropExpr) :
    r.grammar (fun a => a = .objectPropertyCharacteristic anns c p) ↔
      Expansion e .alternatives r [c] ∧ Operand r p := by
  cases r <;> cases c <;> simp [Profile.grammar,EL.AxiomSet,QL.AxiomSet,RL.AxiomSet,
    EL.characteristic_iff,ql,QL.Characteristic,rl,expansion_iff,Branch,Operand]

#print axioms expansion_iff
#print axioms unused_reflexive
#print axioms printed_single
#print axioms printed_pair
#print axioms grammar_iff
end L4Factoidal.OWL.Profiles.Characteristics
