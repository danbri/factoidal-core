/-
OWL 2 Structural Specification §2.3 and rdf:PlainLiteral §§2–3.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
https://www.w3.org/TR/2012/REC-rdf-plain-literal-20121211/

Both the abbreviation and the explicit lexical form refer to the
langtag production. No lookup in a subtag registry is required.
-/
import L4Factoidal.RDF.Bcp47
import L4Factoidal.OWL.StringSemantics

namespace L4Factoidal.OWL.DS.Strings
open L4Factoidal.RDF

def bcp47 (v : Bcp47.Edition) : Tags where
  langtag := Bcp47.langtag v
  nonempty := Bcp47.langtag_nonempty
  noAt := Bcp47.langtag_noAt
  lower := (Bcp47.langtag_lower v _).mpr

/-- Changing the edition of this production changes neither the
admitted forms nor the resulting lowercase pairs. -/
theorem same_tags : bcp47 .rfc4646 = bcp47 .rfc5646 := by
  have eq : Bcp47.langtag .rfc4646 = Bcp47.langtag .rfc5646 :=
    funext fun s => propext (Bcp47.langtag_iff s)
  unfold bcp47
  congr

theorem same_pairs (dt : WfIri) (text : String) (x : Value) :
    Lex (bcp47 .rfc4646) dt text x ↔ Lex (bcp47 .rfc5646) dt text x := by
  rw [same_tags]

theorem tag_value {v : Bcp47.Edition} {s t : String} (text : Text s) (tag : Bcp47.langtag v t) :
    Lex (bcp47 v) rdfPlainLiteral (s ++ "@" ++ t) (.tagged s t.toLower) :=
  .inr ⟨rfl,s,t,text,.inr tag,rfl,(if_neg (Bcp47.langtag_nonempty tag)).symm⟩

#print axioms same_tags
#print axioms same_pairs
#print axioms tag_value
end L4Factoidal.OWL.DS.Strings
