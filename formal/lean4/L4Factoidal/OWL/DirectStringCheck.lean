/-
OWL 2 Structural Specification §§2.3, 4.3 and 5.7 (second edition).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
rdf:PlainLiteral (second edition), §§2–3.
https://www.w3.org/TR/2012/REC-rdf-plain-literal-20121211/

An executable client for the two lexical mappings in DS.Strings.Lex.
The input is an expanded datatype and lexical form. Language tags
use the langtag production, independently of registration or of any
additional constraints on processors. Both BCP 47 editions give the
same result. Only the tag is lowercased.
-/
import L4Factoidal.OWL.DirectLanguageTag
import L4Factoidal.RDF.Bcp47Check

namespace L4Factoidal.OWL.DirectStringCheck
open L4Factoidal.RDF DS DS.Strings

/-- Separate the final tag. The content may contain earlier @ signs.
Even the empty tag requires a delimiter. -/
private def divide (form : String) : Option (String × String) :=
  let cs := form.toList.reverse
  match cs.dropWhile (· != '@') with
  | '@' :: rest => some (String.ofList rest.reverse,
      String.ofList (cs.takeWhile (· != '@')).reverse)
  | _ => none

private theorem divide_sound {form s t : String} (h : divide form = some (s,t)) :
    form = s ++ "@" ++ t := by
  have parts := List.takeWhile_append_dropWhile (l := form.toList.reverse) (p := (· != '@'))
  unfold divide at h
  dsimp only at h
  split at h
  · rename_i rest eq
    rw [eq] at parts
    cases h
    apply String.toList_injective
    apply List.reverse_inj.mp
    simpa [String.toList_append,List.reverse_append,show "@".toList = ['@'] by rfl]
      using parts.symm
  · contradiction

private theorem divide_complete (s t : String) (h : '@' ∉ t.toList) :
    divide (s ++ "@" ++ t) = some (s,t) := by
  have ok : ∀ c ∈ t.toList.reverse, (c != '@') = true := by
    intro c hc
    exact bne_iff_ne.mpr (fun eq => h (eq ▸ List.mem_reverse.mp hc))
  simp only [divide,String.toList_append,List.reverse_append,
    List.takeWhile_append_of_pos ok,List.dropWhile_append_of_pos ok]
  simp [show "@".toList = ['@'] by rfl]

private def plainValue (s t : String) : Option Value :=
  if Text s ∧ (t = "" ∨ Bcp47.Check.ordinary t = true) then
    some (if t = "" then .text s else .tagged s t.toLower)
  else none

/-- Other datatypes have no entries in this two-datatype relation.
They can have their own mappings in a larger datatype map. -/
def decode (dt : WfIri) (form : String) : Option Value :=
  if dt = xsdString then
    if Text form then some (.text form) else none
  else if dt = rdfPlainLiteral then
    (divide form).bind fun p => plainValue p.1 p.2
  else none

theorem decode_iff (v : Bcp47.Edition) (dt : WfIri) (form : String) (x : Value) :
    decode dt form = some x ↔ Lex (bcp47 v) dt form x := by
  constructor
  · intro hit
    unfold decode at hit
    split at hit
    · rename_i name
      split at hit
      · rename_i valid
        exact .inl ⟨name,valid,(Option.some.inj hit).symm⟩
      · contradiction
    split at hit
    · rename_i name
      obtain ⟨⟨s,t⟩,eq,value⟩ := Option.bind_eq_some_iff.mp hit
      simp only [plainValue] at value
      split at value
      · rename_i valid
        exact .inr ⟨name,s,t,valid.1,valid.2.imp_right (Bcp47.Check.ordinary_iff v t).mp,
          divide_sound eq,(Option.some.inj value).symm⟩
      · contradiction
    · contradiction
  · rintro (⟨rfl,hs,rfl⟩ | ⟨rfl,s,t,hs,ht,rfl,rfl⟩)
    · rw [decode,if_pos rfl,if_pos hs]
    · have noAt : '@' ∉ t.toList := by
        rcases ht with rfl | lang
        · decide
        · exact (bcp47 v).noAt lang
      have tag : t = "" ∨ Bcp47.Check.ordinary t = true :=
        ht.imp_right (Bcp47.Check.ordinary_iff v t).mpr
      rw [decode,if_neg (by decide : rdfPlainLiteral ≠ xsdString),if_pos rfl,
        divide_complete s t noAt,Option.bind_some]
      exact if_pos ⟨hs,tag⟩

variable {A : Type} {D : DatatypeMap A} (laws : Laws D) {v : Bcp47.Edition}
    (tags : laws.tags = bcp47 v) {dt : WfIri} (kind : dt = xsdString ∨ dt = rdfPlainLiteral)

include tags kind

/-- Agreement includes missing lexical values as well as successful reads. -/
theorem lexical (form : String) :
    (decode dt form).map laws.encode = D.lexical dt form := by
  apply Option.ext
  intro a
  rw [Option.map_eq_some_iff,laws.lexical kind,tags]
  simp only [decode_iff v]

theorem lexicalSpace_iff (form : String) :
    (decode dt form).isSome = true ↔ D.lexicalSpace dt form := by
  unfold DatatypeMap.lexicalSpace
  rw [← lexical laws tags kind,← Option.isSome_iff_exists,Option.isSome_map]

#guard decode xsdString "" == some (.text "")
#guard decode xsdString "a@EN" == some (.text "a@EN")
#guard decode xsdString "a\u0000b" == none
#guard decode rdfPlainLiteral "@" == some (.text "")
#guard decode rdfPlainLiteral "a@b@" == some (.text "a@b")
#guard decode rdfPlainLiteral "@EN" == some (.tagged "" "en")
#guard decode rdfPlainLiteral "Mr@Host@EN-GB" == some (.tagged "Mr@Host" "en-gb")
#guard decode rdfPlainLiteral "Été 🌿@fr" == some (.tagged "Été 🌿" "fr")
#guard decode rdfPlainLiteral "No use of rdf:PlainLiteral in old rdf serializations@en" ==
  some (.tagged "No use of rdf:PlainLiteral in old rdf serializations" "en")
#guard decode rdfPlainLiteral "x@en-x-private" == some (.tagged "x" "en-x-private")
#guard decode rdfPlainLiteral "x@x-private" == none
#guard decode rdfPlainLiteral "x@i-Klingon" == none
#guard decode rdfPlainLiteral "x@en--GB" == none
#guard decode rdfPlainLiteral "x\u0000@en" == none
#guard decode rdfPlainLiteral "x" == none
#guard decode rdfPlainLiteral "" == none
#guard decode rdfLangString "x@en" == none

#print axioms decode_iff
#print axioms lexical
#print axioms lexicalSpace_iff
end L4Factoidal.OWL.DirectStringCheck
