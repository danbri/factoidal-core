/-
Operational conversion of OWL float and double literals. This client
uses the XSD 1.1 reference rounding rule from FloatingMapping with the
lexical reader from FloatingReader. No machine Float conversion
intervenes. A missing result can also indicate the reader's budget.
-/
import L4Factoidal.OWL.FloatingMapping
import L4Factoidal.OWL.FloatingReader

namespace L4Factoidal.OWL.DS.Floating
open L4Factoidal.RDF

/-- Convert a typed literal to a format and a value within that format.
Check the datatype before trying to read the numeric lexical form.
Unlimited conversion should only be selected for trusted inputs. -/
def readCodeWith (b : Reader.Budget) (l : WfLiteral) : Option (Format × Value) := do
  if l.val.direction ≠ none then none
  else
    let f ← format (literalTerm l).1
    let x ← (Reader.parseWith b (literalTerm l).2).map (reference.interpret f)
    return (f, x)

theorem readCodeWith_eq {b : Reader.Budget} {l : WfLiteral}
    (h : Reader.Within b (literalTerm l).2) : readCodeWith b l = code l := by
  simp only [readCodeWith, code, Rule.lexical, Reader.parseWith_eq h]

theorem readCodeWith_iff {b : Reader.Budget} {l : WfLiteral} {f : Format} {x : Value} :
    readCodeWith b l = some (f, x) ↔ code l = some (f, x) ∧ Reader.Within b (literalTerm l).2 := by
  constructor
  · intro h
    have ok : Reader.Within b (literalTerm l).2 := by
      cases e : Reader.parseWith b (literalTerm l).2 with
      | some i => exact (Reader.parseWith_iff.mp e).2
      | none => simp [readCodeWith, e] at h
    exact ⟨(readCodeWith_eq ok).symm.trans h, ok⟩
  · rintro ⟨h, ok⟩
    exact (readCodeWith_eq ok).trans h

theorem readCodeWith_sound {b : Reader.Budget} {l : WfLiteral} {f : Format} {x : Value}
    (h : readCodeWith b l = some (f, x)) : code l = some (f, x) :=
  (readCodeWith_iff.mp h).1

/-- Without a resource cutoff the executable conversion agrees with
the reference mapping for every literal, including absent values. -/
theorem readCodeWith_unlimited (l : WfLiteral) : readCodeWith .unlimited l = code l :=
  readCodeWith_eq (Reader.within_unlimited _)

/-- The default catalogue client keeps the bounded policy. -/
def readCode (l : WfLiteral) : Option (Format × Value) := readCodeWith Reader.defaultBudget l

theorem readCode_eq {l : WfLiteral} (h : Reader.WithinBudget (literalTerm l).2) :
    readCode l = code l := readCodeWith_eq h

theorem readCode_iff {l : WfLiteral} {f : Format} {x : Value} :
    readCode l = some (f, x) ↔ code l = some (f, x) ∧ Reader.WithinBudget (literalTerm l).2 :=
  readCodeWith_iff

theorem readCode_sound {l : WfLiteral} {f : Format} {x : Value}
    (h : readCode l = some (f, x)) : code l = some (f, x) :=
  readCodeWith_sound h

#print axioms readCodeWith_iff
#print axioms readCodeWith_unlimited
#print axioms readCode_eq
#print axioms readCode_iff
#print axioms readCode_sound

end L4Factoidal.OWL.DS.Floating
