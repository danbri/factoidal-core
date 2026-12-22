/-
OWL 2 Structural Specification §4.3 (11 December 2012).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Strings
XSD 1.1 Part 2 §§1.3, 3.4.1–4, 3.4.6–7 and 4.1.4 (5 April 2012).
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#normalizedString
XML 1.0 (Fifth Edition) §2.3 [4], [4a], [5] and [7].
https://www.w3.org/TR/2008/REC-xml-20081126/#sec-common-syn
Namespaces in XML 1.0 (Third Edition) §3 [4].
https://www.w3.org/TR/2009/REC-xml-names-20091208/#NT-NCName

These six lexical and value spaces are subsets of xsd:string.
Membership is a predicate on the original sequence of characters.
XML Schema validation can normalise white space before checking
a lexical form. No such processing is part of this predicate.
-/
import L4Factoidal.OWL.DatatypeVocabulary
import L4Factoidal.OWL.StringSemantics

namespace L4Factoidal.OWL.DS.DerivedStrings
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

def Named (u : WfIri) : Prop := XsdString u.val ∧ u ≠ xsdString

instance (u : WfIri) : Decidable (Named u) := by unfold Named; infer_instance

/-- §3.4.1. Ordinary spaces are unrestricted. -/
def Normalized (s : String) : Prop :=
  Strings.Text s ∧ ∀ c ∈ s.toList, c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ '\t'

instance (s : String) : Decidable (Normalized s) := by unfold Normalized; infer_instance

/-- §3.4.2. Leading, trailing and adjacent spaces are excluded.
The empty string satisfies all three conditions. -/
def Token (s : String) : Prop :=
  Normalized s ∧ s.toList.head? ≠ some ' ' ∧ s.toList.getLast? ≠ some ' ' ∧
    (' ',' ') ∉ s.toList.zip s.toList.tail

instance (s : String) : Decidable (Token s) := by unfold Token; infer_instance

abbrev Letter (c : Char) : Prop := ('A' ≤ c ∧ c ≤ 'Z') ∨ ('a' ≤ c ∧ c ≤ 'z')
abbrev Digit (c : Char) : Prop := '0' ≤ c ∧ c ≤ '9'

/-- §3.4.3. The first field contains one to eight ASCII letters.
Later fields may also contain ASCII digits. -/
def Fields : List (List Char) → Prop
  | [] => False
  | first :: rest =>
    (1 ≤ first.length ∧ first.length ≤ 8 ∧ ∀ c ∈ first, Letter c) ∧
    ∀ t ∈ rest, 1 ≤ t.length ∧ t.length ≤ 8 ∧ ∀ c ∈ t, Letter c ∨ Digit c

instance (xs : List (List Char)) : Decidable (Fields xs) := by
  cases xs <;> unfold Fields <;> infer_instance

/-- Exactly [a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*. Registration and
additional BCP 47 well-formedness restrictions do not apply. -/
def Language (cs : List Char) : Prop :=
  ∃ xs, Fields xs ∧ ['-'].intercalate xs = cs

theorem language_iff (cs : List Char) : Language cs ↔ Fields (cs.splitOn '-') := by
  constructor
  · rintro ⟨_ | ⟨first,rest⟩,ok,rfl⟩
    · exact False.elim ok
    · have noDash : ∀ t ∈ first :: rest, '-' ∉ t := by
        intro t ht dash
        rcases List.mem_cons.mp ht with rfl | member
        · exact (by decide : ¬ Letter '-') (ok.1.2.2 _ dash)
        · exact (by decide : ¬ (Letter '-' ∨ Digit '-')) ((ok.2 t member).2.2 _ dash)
      rw [List.splitOn_intercalate '-' noDash (by simp)]
      exact ok
  · exact fun h => ⟨_,h,List.intercalate_splitOn _⟩

instance (cs : List Char) : Decidable (Language cs) :=
  decidable_of_iff _ (language_iff cs).symm

/-- XML 1.0 [4]. A colon can appear even at the start of a Name. -/
def NameStartChar (c : Char) : Prop :=
  let n := c.toNat
  c = ':' ∨ Letter c ∨ c = '_' ∨
    (0xc0 ≤ n ∧ n ≤ 0xd6) ∨ (0xd8 ≤ n ∧ n ≤ 0xf6) ∨
    (0xf8 ≤ n ∧ n ≤ 0x2ff) ∨ (0x370 ≤ n ∧ n ≤ 0x37d) ∨
    (0x37f ≤ n ∧ n ≤ 0x1fff) ∨ (0x200c ≤ n ∧ n ≤ 0x200d) ∨
    (0x2070 ≤ n ∧ n ≤ 0x218f) ∨ (0x2c00 ≤ n ∧ n ≤ 0x2fef) ∨
    (0x3001 ≤ n ∧ n ≤ 0xd7ff) ∨ (0xf900 ≤ n ∧ n ≤ 0xfdcf) ∨
    (0xfdf0 ≤ n ∧ n ≤ 0xfffd) ∨ (0x10000 ≤ n ∧ n ≤ 0xeffff)

instance (c : Char) : Decidable (NameStartChar c) := by unfold NameStartChar; infer_instance

/-- XML 1.0 [4a]. -/
def NameChar (c : Char) : Prop :=
  NameStartChar c ∨ c = '-' ∨ c = '.' ∨ Digit c ∨ c.toNat = 0xb7 ∨
    (0x300 ≤ c.toNat ∧ c.toNat ≤ 0x36f) ∨ (0x203f ≤ c.toNat ∧ c.toNat ≤ 0x2040)

instance (c : Char) : Decidable (NameChar c) := by unfold NameChar; infer_instance

/-- §3.4.4 and XML 1.0 [7]. -/
def Nmtoken (cs : List Char) : Prop := cs ≠ [] ∧ ∀ c ∈ cs, NameChar c

instance (cs : List Char) : Decidable (Nmtoken cs) := by unfold Nmtoken; infer_instance

/-- §3.4.6 and XML 1.0 [5]. -/
def Name : List Char → Prop
  | [] => False
  | c :: tail => NameStartChar c ∧ ∀ d ∈ tail, NameChar d

instance (cs : List Char) : Decidable (Name cs) := by cases cs <;> unfold Name <;> infer_instance

/-- §3.4.7 and Namespaces in XML 1.0 [4]. -/
def NCName (cs : List Char) : Prop := Name cs ∧ ':' ∉ cs

instance (cs : List Char) : Decidable (NCName cs) := by unfold NCName; infer_instance

/-- Membership in each derived type uses the same string value,
including case and the exact sequence of Unicode code points. -/
def Valid (u : WfIri) (s : String) : Prop :=
  (u.val = xsd "normalizedString" ∧ Normalized s) ∨
  (Token s ∧ (u.val = xsd "token" ∨
    (u.val = xsd "language" ∧ Language s.toList) ∨
    (u.val = xsd "Name" ∧ Name s.toList) ∨
    (u.val = xsd "NCName" ∧ NCName s.toList) ∨
    (u.val = xsd "NMTOKEN" ∧ Nmtoken s.toList)))

instance (u : WfIri) (s : String) : Decidable (Valid u s) := by unfold Valid; infer_instance

variable {u : WfIri} {s : String}

theorem named (h : Valid u s) : Named u := by
  simp only [Named,ne_eq,Subtype.ext_iff]
  rcases h with ⟨eq,_⟩ | ⟨_,eq | ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨eq,_⟩⟩ <;> rw [eq] <;> decide

theorem normalized (h : Valid u s) : Normalized s :=
  h.elim And.right fun ht => ht.1.1

theorem text (h : Valid u s) : Strings.Text s := (normalized h).1

/-- Use one common witness for all six value spaces. -/
theorem inhabited (h : Named u) : ∃ s, Valid u s := by
  refine ⟨"a",?_⟩
  unfold Valid
  rcases h.1 with eq | eq | eq | eq | eq | eq | eq
  · exact (h.2 (Subtype.ext eq)).elim
  all_goals rw [eq]; decide

theorem string_member (T : Strings.Tags) (h : Valid u s) :
    Strings.Space T xsdString (.text s) :=
  Strings.Space.string_iff.mpr ⟨s,text h,rfl⟩

theorem plain_member (T : Strings.Tags) (h : Valid u s) :
    Strings.Space T rdfPlainLiteral (.text s) :=
  Strings.Space.text (text h)

#print axioms language_iff
#print axioms named
#print axioms normalized
#print axioms text
#print axioms inhabited
#print axioms string_member
#print axioms plain_member
end L4Factoidal.OWL.DS.DerivedStrings
