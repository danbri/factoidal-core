/-
Executable OWL 2 time literal mapping and agreement with the grammar.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Time_Instants
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#dateTime

Reader.decode recovers the written fields. TimeLexical supplies the
conditions on the calendar, clock and offset, and the exact value.
-/
import L4Factoidal.OWL.TimeLexical
import L4Factoidal.OWL.TimeReader

namespace L4Factoidal.OWL.DS.Time
open L4Factoidal.RDF

/-- Apply the two datatypes' lexical constraints to the unmodified
literal spelling, retaining the offset and all decimal precision. -/
def readLexical (t : WfIri) (s : String) : Option Value :=
  (Reader.decode s.toList).bind fun p => if p.legal t then some p.value else none

def readCode (l : WfLiteral) : Option Value :=
  if l.val.direction = none then readLexical (literalTerm l).1 (literalTerm l).2 else none

theorem readLexical_iff {t : WfIri} {s : String} {x : Value} :
    readLexical t s = some x ↔ Form t s x := by
  rw [readLexical, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨p, found, val⟩
    split at val
    next legal => exact ⟨p, legal, (Reader.decode_iff.mp found).2, Option.some.inj val⟩
    next => contradiction
  · rintro ⟨p, legal, rendered, rfl⟩
    exact ⟨p, Reader.decode_iff.mpr ⟨legal.1, rendered⟩, if_pos legal⟩

/-- Equality of partial mappings covers both successful decoding
and rejection outside the grammatical lexical space. -/
theorem readLexical_eq (t : WfIri) (s : String) : readLexical t s = lexical t s :=
  Option.ext fun _ => readLexical_iff.trans lexical_iff.symm

theorem readCode_eq (l : WfLiteral) : readCode l = code l := by
  rw [readCode, code, readLexical_eq]

theorem readStamp_iff {s : String} {x : Value} :
    readLexical dateTimeStamp s = some x ↔
      readLexical dateTime s = some x ∧ x.zone ≠ none := by
  rw [readLexical_eq, readLexical_eq, stamp_iff]

#print axioms readLexical_iff
#print axioms readLexical_eq
#print axioms readCode_eq
#print axioms readStamp_iff

end L4Factoidal.OWL.DS.Time
