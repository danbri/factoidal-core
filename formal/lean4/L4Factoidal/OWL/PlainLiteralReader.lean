/-
Application policy for rdf:PlainLiteral §2. An optional rejection is
distinct from failure of the lexical mapping. Registration information
is supplied by a client for a particular registry snapshot.
-/
import L4Factoidal.OWL.PlainLiteralPolicy
import L4Factoidal.OWL.DirectStringCheck

namespace L4Factoidal.OWL.PlainLiteralReader
open L4Factoidal.RDF DS.Strings PlainLiteralPolicy DirectStringCheck

/-- Both policies use the same lexical mapping. -/
inductive Mode
  | accept
  | rejectUnregistered

/-- Called only for the lowercased tag of a denoting tagged string.
An answer of true reports at least one unregistered subtag. -/
abbrev Lookup := String → Bool

def process (mode : Mode) (lookup : Lookup) (dt : WfIri) (form : String) : Option Value :=
  match decode dt form with
  | some (.tagged text tag) =>
    match mode with
    | .accept => some (.tagged text tag)
    | .rejectUnregistered => if lookup tag then none else some (.tagged text tag)
  | other => other

theorem accept (lookup : Lookup) (dt : WfIri) (form : String) :
    process .accept lookup dt form = decode dt form := by
  unfold process
  cases decode dt form with
  | none => rfl
  | some x => cases x <;> rfl

/-- At a fixed input, the two modes realise exactly the permitted
outcomes. This assumes that the external lookup reports the predicate
of the chosen snapshot on the same keys. -/
theorem exact_options (v : Bcp47.Edition) {u : Unregistered} {lookup : Lookup}
    (correct : ∀ t, lookup t = true ↔ u t) (dt : WfIri) (form : String)
    (answer : Option Value) :
    Permitted v u dt form answer ↔ ∃ mode, process mode lookup dt form = answer := by
  have modes : (∃ mode, process mode lookup dt form = answer) ↔
      process .accept lookup dt form = answer ∨ process .rejectUnregistered lookup dt form = answer :=
    ⟨by rintro ⟨mode,h⟩; cases mode; exact .inl h; exact .inr h,
      fun h => h.elim (fun h => ⟨.accept,h⟩) (fun h => ⟨.rejectUnregistered,h⟩)⟩
  rw [modes,accept]
  cases h : decode dt form with
  | none =>
    have no (x : Value) : ¬ Lex (bcp47 v) dt form x := fun hx => by
      have yes := (decode_iff v _ _ _).mpr hx
      rw [h] at yes
      contradiction
    cases answer <;> simp [Permitted,no,process,h]
  | some x =>
    rw [of_denotation u ((decode_iff v dt form x).mp h)]
    cases x with
    | text s => simp [rejectable,process,h,eq_comm]
    | tagged s t =>
      by_cases hu : u t
      · simp [process,h,(correct t).mpr hu,rejectable,hu,eq_comm]
      · have miss : lookup t = false := Bool.eq_false_iff.mpr (mt (correct t).mp hu)
        simp [process,h,miss,rejectable,hu,eq_comm]

-- A test snapshot for the §2 example. It makes no assertion about
-- the current registry.
private def exampleLookup (t : String) := t == "en-fubar"
#guard process .accept exampleLookup DS.rdfPlainLiteral "text@EN-fubar" ==
  some (.tagged "text" "en-fubar")
#guard process .rejectUnregistered exampleLookup DS.rdfPlainLiteral "text@EN-fubar" == none
#guard process .rejectUnregistered exampleLookup DS.rdfPlainLiteral "text@en" ==
  some (.tagged "text" "en")
#guard process .rejectUnregistered (fun _ => true) DS.rdfPlainLiteral "text@" == some (.text "text")
#guard process .accept exampleLookup DS.rdfPlainLiteral "text@en-a" == none
#guard process .rejectUnregistered exampleLookup DS.rdfPlainLiteral "text@en-a" == none

#print axioms accept
#print axioms exact_options
end L4Factoidal.OWL.PlainLiteralReader
