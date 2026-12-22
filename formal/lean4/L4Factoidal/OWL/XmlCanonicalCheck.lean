/-
A sufficient rejection test for OWL 2 §4.8 XML literals under the
RDF 2004 §5.1 requirement of exclusive canonical XML. It examines
only an element name at the very beginning and its first separator.
A negative search result gives no evidence of lexical validity.
-/
import L4Factoidal.OWL.DirectXmlCanonical
import L4Factoidal.OWL.JointLiteralScope

namespace L4Factoidal.OWL.XmlCanonicalCheck
open L4Factoidal.RDF DS XmlLiteral RdfBased.JointDatatypes

private def malformed : List Char → Bool
  | [] => true
  | c :: cs =>
    if c = '>' then false
    else if c = ' ' then
      match cs with
      | [] => true
      | a :: _ => !decide (NameUnit a)
    else if NameUnit c then malformed cs
    else true

/-- Never search inside text, quoted values, comments or processing
instructions. In particular, the first space stops the name scan. -/
def rejectText (t : String) : Bool :=
  match t.toList with
  | '<' :: c :: cs =>
    if c = '!' ∨ c = '?' ∨ c = '/' then false
    else if NameUnit c then malformed cs else true
  | _ => false

/-- Check the original lexical form, without reserialising the XML. -/
def reject (l : WfLiteral) : Bool :=
  (literalTerm l).1 == rdfXMLLiteral && rejectText (literalTerm l).2

private theorem respects_name (name : List Char) {tail : List Char}
    (ok : ∀ c ∈ name, NameUnit c) (sep : AfterName tail) :
    malformed (name ++ tail) = false := by
  induction name with
  | nil =>
    rcases sep with ⟨_,rfl⟩ | ⟨c,_,hc,rfl⟩
    · rfl
    · simp [malformed,hc]
  | cons c cs ih =>
    obtain ⟨hc,hs⟩ := List.forall_mem_cons.mp ok
    have space : c ≠ ' ' := by
      rintro rfl
      exact (by decide : ¬ NameUnit ' ') hc
    change malformed (c :: (cs ++ tail)) = false
    rw [malformed.eq_def]
    simp only [if_neg hc.2.2,if_neg space,if_pos hc]
    exact ih hs

theorem violates {t : String} (bad : rejectText t = true) : ¬ InitialMarkup t := by
  intro markup
  unfold rejectText at bad
  split at bad
  · rename_i c cs eq
    rcases markup c cs eq with rfl | rfl | rfl | ⟨hc,name,tail,ok,sep,rfl⟩
    · contradiction
    · contradiction
    · contradiction
    · rw [if_pos hc,respects_name name ok sep] at bad
      split at bad <;> contradiction
  · contradiction

theorem not_lexical {s : XmlLiteral.Syntax} (law : CanonicalStart s)
    {t : String} (bad : rejectText t = true) : ¬ s.lexical t :=
  fun h => violates bad (law.lexical h)

theorem sound (o : Options) (law : CanonicalStart o.xml)
    {l : WfLiteral} (bad : reject l = true) :
    ¬ (Struct.DL.allNames (direct o)).literals l := by
  simp only [reject,Bool.and_eq_true,beq_iff_eq] at bad
  rintro ⟨x,h⟩
  unfold DatatypeMap.value at h
  split at h
  · rw [bad.1] at h
    exact not_lexical law bad.2 ((JointLiteralScope.xml_iff o _).mp ⟨x,h⟩)
  · contradiction

#print axioms violates
#print axioms not_lexical
#print axioms sound
end L4Factoidal.OWL.XmlCanonicalCheck
