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

/-- Interpret a string on the shared literal carrier. An abbreviation
supplies its tag separately. Even the empty string and strings with
an @ sign can inhabit the tag field of this carrier. Neither can be
a valid tag in the grammar. The untagged branch uses the datatype and
lexical form after expanding any bare string abbreviation. -/
def DenotesForm (v : Bcp47.Edition) (l : WfLiteral) (x : Value) : Prop :=
  l.val.direction = none ∧
    match l.val.langTag with
    | some t => Text l.val.lexicalForm ∧ Bcp47.langtag v t ∧ x = .tagged l.val.lexicalForm t.toLower
    | none => Lex (bcp47 v) l.val.datatype l.val.lexicalForm x

/-- The tag premise is essential. Expanding before checking would
collapse an empty tag into the trailing @ of an untagged literal. -/
theorem denotesForm_iff (v : Bcp47.Edition) (l : WfLiteral) (x : Value) :
    DenotesForm v l x ↔ l.val.direction = none ∧
      (∀ t ∈ l.val.langTag, Bcp47.langtag v t) ∧
      Lex (bcp47 v) (literalTerm l).1 (literalTerm l).2 x := by
  unfold DenotesForm
  apply and_congr_right
  intro dir
  cases ht : l.val.langTag with
  | none => simp [literalTerm,dir,ht]
  | some t =>
    simp only [literalTerm,dir,ht,Option.mem_some_iff,forall_eq']
    constructor
    · rintro ⟨text,tag,rfl⟩
      exact ⟨tag,tag_value text tag⟩
    · rintro ⟨tag,h⟩
      have text : Text l.val.lexicalForm := by
        rcases h with ⟨name,_⟩ | ⟨_,s,u,valid,good,eq,_⟩
        · exact (by decide : rdfPlainLiteral ≠ xsdString) name |>.elim
        · have clean : '@' ∉ u.toList := by
            rcases good with rfl | g
            · decide
            · exact (bcp47 v).noAt g
          exact (split_unique (Bcp47.langtag_noAt tag) clean eq).1.symm ▸ valid
      exact ⟨text,tag,h.functional (tag_value text tag)⟩

#print axioms denotesForm_iff
#print axioms same_tags
#print axioms same_pairs
#print axioms tag_value
end L4Factoidal.OWL.DS.Strings
