/-
Executable numeric observations for structural clients. The reference
lexical mapping depends only on the grammar. This reader is proved
equal to it on every literal, including cases outside the lexical space.
-/
import L4Factoidal.OWL.NumericSemantics
import L4Factoidal.OWL.NumericReader

namespace L4Factoidal.OWL.DS.Numeric
open L4Factoidal.RDF

def readLexical (dt : WfIri) (s : String) : Option Rat :=
  if dt = rationalIRI then Reader.rational s
  else if dt = xsdDecimal then Reader.decimal s
  else (Reader.integer s).bind fun z => if inBounds dt z then some ↑z else none

def readCode (l : WfLiteral) : Option Rat :=
  if l.val.direction = none then readLexical (literalTerm l).1 (literalTerm l).2 else none

theorem readLexical_eq (dt : WfIri) (s : String) : readLexical dt s = lexical dt s := by
  simp only [readLexical, Reader.integer_eq, Reader.decimal_eq, Reader.rational_eq, lexical]

theorem readCode_eq (l : WfLiteral) : readCode l = code l := by
  simp only [readCode, readLexical_eq, code]

#print axioms readLexical_eq
#print axioms readCode_eq

end L4Factoidal.OWL.DS.Numeric
