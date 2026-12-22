/-
An untrusted reader proposes a forest. Acceptance requires the
independent grammar, the canonical namespace and attribute rules,
and exact equality to the *original* proposed lexical form.
A reader rejection, a different spelling or a form outside this
fragment leaves the question open.
-/
import L4Factoidal.OWL.DirectXmlContent
import L4Factoidal.XML.Parser

namespace L4Factoidal.OWL.XmlContentCheck
open DS.XmlLiteral DS.XmlLiteral.Content

local instance (s : String) : Decidable (Name s) := by unfold Name; infer_instance
local instance (s : String) : Decidable (Data s) := by unfold Data; infer_instance
local instance (s : String) : Decidable (Content.Value s) := by unfold Content.Value; infer_instance
local instance (xs : List (List Char)) : Decidable (Address xs) := by
  unfold Address
  split <;> infer_instance
local instance (s : String) : Decidable (Namespace s) := by unfold Namespace; infer_instance
local instance (a : Attribute) : Decidable a.Allowed := by unfold Attribute.Allowed; infer_instance
local instance (a b : Attribute) : Decidable (a.Before b) := by unfold Attribute.Before; infer_instance

def ordered : (e : Expanded) → Decidable (Ordered e)
  | .empty => isTrue True.intro
  | .text _ more => by
    letI := ordered more
    rw [Ordered]
    infer_instance
  | .element _ _ _ inside more => by
    letI := ordered inside
    letI := ordered more
    rw [Ordered]
    infer_instance

def verify (e : Expanded) (s : String) : Bool :=
  @decide (Ordered e) (ordered e) && canonical e == s

theorem verify_iff (e : Expanded) (s : String) :
    verify e s = true ↔ Ordered e ∧ canonical e = s := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]

theorem exists_iff (s : String) : (∃ e, verify e s = true) ↔ fragment.lexical s := by
  simp only [verify_iff,lexical_iff]

/-- Collect the default namespace and keep ordinary attributes in
source order. An inherited declaration on one sibling is unavailable
to the next. Decoding need not be trusted for soundness. -/
private def forest : List XML.Node → Option Surface
  | [] => some .empty
  | .text s :: more => do return .text s (← forest more)
  | .element n attrs children :: more => do
    let declared := (attrs.find? (·.name == "xmlns")).map (·.value)
    let fields := attrs.filterMap fun a =>
      if a.name == "xmlns" then none else some (Attribute.mk a.name a.value)
    return .element n declared fields (← forest children) (← forest more)
  | _ => none

def propose (s : String) : Option Expanded := do
  let parsed ← (XML.parseXML ("<host>" ++ s ++ "</host>")).toOption
  let .element _ _ children := parsed.root | none
  return expand "" (← forest children)

def check (s : String) : Bool := (propose s).any fun e => verify e s

theorem sound {s : String} (ok : check s = true) : fragment.lexical s := by
  simp only [check,Option.any_eq_true] at ok
  obtain ⟨e,_,valid⟩ := ok
  exact (exists_iff s).mp ⟨e,valid⟩

theorem sound_in {x : Syntax} (inc : Included x) {s : String} (ok : check s = true) :
    x.lexical s := inc s (sound ok)

#print axioms verify_iff
#print axioms exists_iff
#print axioms sound
#print axioms sound_in
end L4Factoidal.OWL.XmlContentCheck
