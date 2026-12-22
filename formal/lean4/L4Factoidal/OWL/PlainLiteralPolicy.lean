/-
rdf:PlainLiteral (second edition) §§2–3.
https://www.w3.org/TR/2012/REC-rdf-plain-literal-20121211/#Syntax

Section 2 permits a processor to reject a tag containing unregistered
subtags. This permission leaves the lexical mapping in §3 unchanged.
The relation below concerns this choice alone, on the two datatypes
of Strings.Lex. It makes no claim about errors in the surrounding syntax.
-/
import L4Factoidal.OWL.DirectLanguageTag

namespace L4Factoidal.OWL.PlainLiteralPolicy
open L4Factoidal.RDF DS DS.Strings

/-- At a supplied IANA registry snapshot, does this lowercase ordinary
tag contain an unregistered subtag? No lookup is needed for plain text. -/
abbrev Unregistered := String → Prop

def rejectable (u : Unregistered) : Value → Prop
  | .text _ => False
  | .tagged _ tag => u tag

def Permitted (v : Bcp47.Edition) (u : Unregistered) (dt : WfIri) (form : String)
    (answer : Option Value) : Prop :=
  match answer with
  | some x => Lex (bcp47 v) dt form x
  | none => (¬ ∃ x, Lex (bcp47 v) dt form x) ∨
      ∃ x, Lex (bcp47 v) dt form x ∧ rejectable u x

variable {v : Bcp47.Edition} {dt : WfIri} {form : String} {x : Value} {u : Unregistered}

theorem some_iff : Permitted v u dt form (some x) ↔ Lex (bcp47 v) dt form x := Iff.rfl

theorem none_iff : Permitted v u dt form none ↔
    (¬ ∃ x, Lex (bcp47 v) dt form x) ∨
      ∃ x, Lex (bcp47 v) dt form x ∧ rejectable u x := Iff.rfl

theorem of_denotation (u : Unregistered) (h : Lex (bcp47 v) dt form x) (answer : Option Value) :
    Permitted v u dt form answer ↔ answer = some x ∨ answer = none ∧ rejectable u x := by
  cases answer with
  | none =>
    simp only [none_iff,not_true_eq_false,show (∃ y, Lex (bcp47 v) dt form y) from ⟨_,h⟩,
      false_or,reduceCtorEq,true_and]
    constructor
    · rintro ⟨y,hy,r⟩
      exact hy.functional h ▸ r
    · exact fun r => ⟨_,h,r⟩
  | some y =>
    simp only [some_iff,Option.some.injEq,reduceCtorEq,false_and,or_false]
    exact ⟨fun hy => hy.functional h,fun e => e.symm ▸ h⟩

/-- Text and pairs without any unregistered subtag must retain their value. -/
theorem forced (h : Lex (bcp47 v) dt form x) (ok : ¬ rejectable u x) (answer : Option Value) :
    Permitted v u dt form answer ↔ answer = some x := by
  simp [of_denotation u h,ok]

/-- As in §2's en-fubar example, the two permitted outcomes coexist
with a unique denotation for the same lexical form. -/
theorem unregistered {s t : String} (text : Text s) (tag : Bcp47.langtag v t)
    (absent : u t.toLower) :
    let f := s ++ "@" ++ t
    let pair := Value.tagged s t.toLower
    Permitted v u rdfPlainLiteral f none ∧
    Permitted v u rdfPlainLiteral f (some pair) ∧
    ∀ y, Lex (bcp47 v) rdfPlainLiteral f y ↔ y = pair := by
  have h := tag_value text tag
  exact ⟨.inr ⟨_,h,absent⟩,h,fun _ => ⟨fun hy => hy.functional h,fun e => e.symm ▸ h⟩⟩

#print axioms some_iff
#print axioms none_iff
#print axioms of_denotation
#print axioms forced
#print axioms unregistered
end L4Factoidal.OWL.PlainLiteralPolicy
