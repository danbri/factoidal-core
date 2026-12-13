/-
Replay the actual checked Direct APIs on the loaded ontology graphs.
The scope of the two theorems below starts at those graphs. The XML
catalogue reader, conversion to RDF, imports and expected labels require
separate validation.
-/
import L4Factoidal.OWL.Conformance
import Wasm.Ops.ReasonDl

namespace Harness.OwlChecked
open L4Factoidal.RDF L4Factoidal.OWL L4Factoidal.OWL.Conformance
open L4Factoidal.JSON L4Wasm.Ops

/-- Missing or malformed envelopes are errors. A null from the public
fragment is indeterminate and can never establish either polarity. -/
def decode (j : Json) (field : String) : Answer :=
  if j.getBool? "ok" != some true then .error else
    match j.getBool? field with
    | some b => .definite b
    | none => match j.field? field with
      | some .null => .unknown
      | _ => .error

theorem decode_definite {j : Json} {field : String} {b : Bool}
    (h : decode j field = .definite b) : j.getBool? field = some b := by
  unfold decode at h
  split at h
  · contradiction
  · split at h
    · rename_i x e
      cases h
      exact e
    · split at h <;> contradiction

def options (fuel : Nat) : String :=
  (Json.object [("fuel", .string (toString fuel))]).toString

def response (task : Conformance.Task) (g goal : Graph) (fuel : Nat) : Json :=
  if task.isEntailment then owlEntailsJson ⟨g, []⟩ ⟨goal, []⟩ (options fuel)
  else owlConsistencyJson ⟨g, []⟩ fuel

def answer (task : Conformance.Task) (j : Json) : Answer :=
  decode j (if task.isEntailment then "entailed" else "consistent")

/-- A correct result always establishes the requested polarity of the
set-based meaning. In particular, neither absence of a refutation nor
silence from a partial procedure can establish a negative result. -/
theorem correct_entailment {task : Conformance.Task} {g goal : Graph} {fuel : Nat}
    (kind : task.isEntailment = true)
    (ok : assess task (answer task (response task g goal fuel)) = .correct) :
    AtomicDirect.Accepted g ∧ AtomicDirect.Accepted goal ∧
    (task.expected = true ↔ AtomicGraph.Entails (.ofList g) (.ofList goal)) := by
  have h := (correct_iff _ _).mp ok
  simp only [answer, response, kind, if_true] at h
  exact owlEntailsJson_graph ⟨g, []⟩ ⟨goal, []⟩ _ (decode_definite h)

theorem correct_consistency {task : Conformance.Task} {g goal : Graph} {fuel : Nat}
    (kind : task.isEntailment = false)
    (ok : assess task (answer task (response task g goal fuel)) = .correct) :
    AtomicDirect.Accepted g ∧
    (task.expected = true ↔ AtomicGraph.Satisfiable (.ofList g)) := by
  have h := (correct_iff _ _).mp ok
  simp only [answer, response, kind, Bool.false_eq_true, if_false] at h
  exact owlConsistencyJson_graph ⟨g, []⟩ _ (decode_definite h)

#guard decode (.object [("ok", .bool true), ("entailed", .null)]) "entailed" == .unknown
#guard decode (.object [("ok", .bool true)]) "consistent" == .error
#guard decode (.object [("ok", .bool false), ("entailed", .bool true)]) "entailed" == .error
#guard decode (.object [("ok", .bool true), ("entailed", .bool false)]) "entailed" ==
  .definite false
#guard owlRefuteFuelOfOpts (options 0) == 0
#guard owlRefuteFuelOfOpts (options 12345) == 12345

#print axioms correct_entailment
#print axioms correct_consistency

end Harness.OwlChecked
