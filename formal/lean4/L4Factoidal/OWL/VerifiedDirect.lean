/-
A client of OWL 2 Direct Semantics (2012) and Conformance §2.2.1.
A successful retrieval gives a logical projection for each family.
Try the existing checker first. When it is undecided, seek a certificate
on the same inputs. Keep the selected proof separate from its rendering
as a response. A recorded failure always takes precedence.
-/
import L4Factoidal.OWL.MappingVerification
import L4Factoidal.OWL.Conformance
import L4Factoidal.OWL.XmlLiteralCheck

namespace L4Factoidal.OWL.Mapping.Resolve.Verified
open L4Factoidal.RDF Struct Conformance

/-- Keep checks that use a specific datatype map distinct from
certificates valid for arbitrary maps. -/
inductive Additional (xs : List Axiom) : Option (List Axiom) → Type where
  | general {goal} (e : Verification.Evidence xs goal) : Additional xs goal
  | xml (h : XmlLiteralCheck.check xs = true) : Additional xs none

namespace Additional
variable {xs : List Axiom} {goal : Option (List Axiom)}

def answer : Additional xs goal → Bool
  | .general e => e.answer
  | .xml .. => false

def description : Additional xs goal → String
  | .general e => e.description
  | .xml .. => "L4Factoidal.OWL.XmlLiteralCheck.check"

def objects : Additional xs goal → Option Nat
  | .general e => e.objects
  | .xml .. => none

def requires {V : Type} (D : DS.DatatypeMap V) : Additional xs goal → Prop
  | .general _ => True
  | .xml .. => DS.XmlLiteral.Injective D

def solve (limits : Finite.Limits) (xs : List Axiom) (goal : Option (List Axiom)) :
    Option (Additional xs goal) :=
  (Verification.solve limits xs goal).map .general <|>
    match goal with
    | none => if h : XmlLiteralCheck.check xs then some (.xml h) else none
    | some _ => none

end Additional

structure Report (xs : List Axiom) (goal : Option (List Axiom)) where
  prior : Direct.Evidence
  extra : Option (Additional xs goal)

variable {xs : List Axiom} {goal : Option (List Axiom)}

def Report.answer (r : Report xs goal) : Option Bool :=
  r.prior.answer <|> r.extra.map (·.answer)

def Report.description (r : Report xs goal) : String :=
  if r.prior.answer.isSome then r.prior.description
  else (r.extra.map (·.description)).getD r.prior.description

def Report.objects (r : Report xs goal) : Option Nat :=
  if r.prior.answer.isSome then none else r.extra.bind (·.objects)

def Report.response (r : Report xs goal) : Option Conformance.Failure → Answer
  | some _ => .error
  | none => (r.answer.map Answer.definite).getD .unknown

theorem Report.retains (r : Report xs goal) {b : Bool} (h : r.prior.answer = some b) :
    r.answer = some b ∧ r.description = r.prior.description ∧ r.objects = none := by
  simp [answer,description,objects,h]

private theorem Report.permitted (r : Report xs goal) (failure : Option Conformance.Failure)
    {P : Prop}
    (base : ∀ {b}, r.prior.answer = some b → (b = true ↔ P))
    (more : ∀ e ∈ r.extra, e.answer = true ↔ P) :
    (r.response failure).permitted P failure := by
  cases failure with
  | some f => exact (error_required _ _ _).mpr rfl
  | none =>
    cases h : r.prior.answer with
    | some b =>
      rw [response,(r.retains h).1]
      exact (sound_definite P b).mpr (base h)
    | none =>
      cases he : r.extra with
      | some e =>
        have a : r.answer = some e.answer := by simp [answer,h,he]
        rw [response,a]
        exact (sound_definite P e.answer).mpr (more e he)
      | none =>
        have a : r.answer = none := by simp [answer,h,he]
        rw [response,a]
        exact ⟨(unknown_iff _ _).mpr rfl, by simp⟩

/-- An unprocessed import list is never treated as a complete closure. -/
def check (limits : Finite.Limits) (p : Ontology) (q : Option Ontology) :
    Report p.axioms (q.map (·.axioms)) :=
  let prior := match q with
    | none => Direct.consistency p
    | some d => Direct.entailment p d
  let extra :=
    if prior.answer.isNone && p.imports.isEmpty && q.all (·.imports.isEmpty)
    then Additional.solve limits p.axioms (q.map (·.axioms))
    else none
  ⟨prior,extra⟩

variable {V : Type} {standard : DS.DatatypeMap V}
  (C : DS.Context standard) (limits : Finite.Limits)
  {r s : Retrieval} {start other : WfIri}

theorem consistency (p : Resolve.Result r start) (scope : StructuralCheck.InScope C.vocab p.logical)
    (laws : (Direct.consistency p.logical).requires C.map)
    (extra : ∀ e ∈ (check limits p.logical none).extra, e.requires C.map)
    (failure : Option Conformance.Failure) :
    ((check limits p.logical none).response failure).permitted
      (C.Consistent (p.theory C scope)) failure := by
  apply Report.permitted
  · exact fun h => Direct.family_consistency C.vocab p scope laws h
  · intro e mem
    cases e with
    | general e => exact p.consistency_context C scope e
    | xml h =>
      change false = true ↔ DS.Satisfiable C.vocab (p.family.axiomSet p.root)
      rw [← p.logical_eq]
      exact iff_of_false Bool.false_ne_true (XmlLiteralCheck.sound C.vocab scope (extra _ mem) h)

theorem entailment (p : Resolve.Result r start) (q : Resolve.Result s other)
    (sp : StructuralCheck.InScope C.vocab p.logical) (sq : StructuralCheck.InScope C.vocab q.logical)
    (laws : (Direct.entailment p.logical q.logical).requires C.map) (failure : Option Conformance.Failure) :
    ((check limits p.logical (some q.logical)).response failure).permitted
      (C.Consequence (p.theory C sp) (q.theory C sq)) failure := by
  apply Report.permitted
  · exact fun h => Direct.family_entailment C.vocab p q sp laws h
  · intro e _
    cases e with
    | general e => exact p.entailment_context C q sp sq e

#print axioms Report.retains
#print axioms consistency
#print axioms entailment
end L4Factoidal.OWL.Mapping.Resolve.Verified
