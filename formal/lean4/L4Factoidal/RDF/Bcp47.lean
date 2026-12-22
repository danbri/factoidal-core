/-
BCP 47, September 2006 and September 2009. The production langtag is
a proper part of Language-Tag. Specify the productions on sequences
of subtags, independently of a reader or registry.
https://www.rfc-editor.org/rfc/rfc4646#section-2.1
https://www.rfc-editor.org/rfc/rfc5646#section-2.1
https://www.rfc-editor.org/rfc/rfc5646#section-2.2.9

The distinct classes matter for rdf:PlainLiteral §2, OWL 2 Structural
Specification §2.3, and RDF 1.1 Concepts §3.3. No IANA validity or
canonical tag selection is inferred from grammar membership.
-/
namespace L4Factoidal.RDF.Bcp47

inductive Edition
  | rfc4646
  | rfc5646
  deriving Repr, DecidableEq

abbrev Subtag := List Char
abbrev Words := List Subtag

/-- ABNF literals are case insensitive. All tests below apply to the
lowercase ASCII spelling. No Unicode equivalences are used. -/
def alpha (c : Char) : Prop := 'a' ≤ c ∧ c ≤ 'z'
def digit (c : Char) : Prop := '0' ≤ c ∧ c ≤ '9'
def alnum (c : Char) : Prop := alpha c ∨ digit c

def token (P : Char → Prop) (lo hi : Nat) (w : Subtag) : Prop :=
  lo ≤ w.length ∧ w.length ≤ hi ∧ ∀ c ∈ w, P c

/-- In 4646 the hyphen belongs to each extended language subtag.
In 5646 it precedes a nonempty extlang if present. -/
def extended (version : Edition) (xs : Words) : Prop :=
  (match version with
    | .rfc4646 => xs.length ≤ 3
    | .rfc5646 => xs = [] ∨ (1 ≤ xs.length ∧ xs.length ≤ 3)) ∧
  ∀ w ∈ xs, token alpha 3 3 w

theorem extended_iff (xs : Words) :
    extended .rfc4646 xs ↔ extended .rfc5646 xs := by
  cases xs <;> simp [extended]

def language (version : Edition) (l : Subtag) (xs : Words) : Prop :=
  (token alpha 2 3 l ∧ extended version xs) ∨
  ((token alpha 4 4 l ∨ token alpha 5 8 l) ∧ xs = [])

def region (w : Subtag) : Prop := token alpha 2 2 w ∨ token digit 3 3 w

def variant (w : Subtag) : Prop :=
  token alnum 5 8 w ∨ (token alnum 4 4 w ∧ digit (w.headD ' '))

def extension : Words → Prop
  | [c] :: rest => alnum c ∧ c ≠ 'x' ∧ rest ≠ [] ∧ ∀ w ∈ rest, token alnum 2 8 w
  | _ => False

def privateUse : Words → Prop
  | ['x'] :: rest => rest ≠ [] ∧ ∀ w ∈ rest, token alnum 1 8 w
  | _ => False

/-- One decomposition of the suffix of a normal language tag.
Multiplicity and order are part of the grammar. -/
structure Tail where
  extlang : Words := []
  script : Option Subtag := none
  area : Option Subtag := none
  variants : Words := []
  extensions : List Words := []
  privatePart : Words := []

def Tail.words (t : Tail) : Words :=
  t.extlang ++ t.script.toList ++ t.area.toList ++ t.variants ++
    t.extensions.flatten ++ t.privatePart

def Tail.allowed (t : Tail) : Prop :=
  (∀ w ∈ t.script, token alpha 4 4 w) ∧ (∀ w ∈ t.area, region w) ∧
  (∀ w ∈ t.variants, variant w) ∧ (∀ e ∈ t.extensions, extension e) ∧
  (t.privatePart = [] ∨ privateUse t.privatePart)

def normal (version : Edition) : Words → Prop
  | [] => False
  | l :: ws => ∃ t : Tail, ws = t.words ∧ language version l t.extlang ∧ t.allowed

theorem normal_iff (ws : Words) : normal .rfc4646 ws ↔ normal .rfc5646 ws := by
  cases ws <;> simp only [normal,language,extended_iff]

theorem primary_length {v : Edition} {l : Subtag} {ws : Words} (h : normal v (l :: ws)) :
    2 ≤ l.length := by
  obtain ⟨_,_,(⟨h,_⟩ | ⟨h | h,_⟩),_⟩ := h
  all_goals exact Nat.le_trans (by decide) h.1

def parts (s : String) : Words := s.toLower.toList.splitOn '-'

def spelling (s : String) : Prop :=
  s.toLower ≠ "" ∧ ∀ c ∈ s.toLower.toList, alnum c ∨ c = '-'

def langtag (v : Edition) (s : String) : Prop := spelling s ∧ normal v (parts s)

theorem langtag_iff (s : String) : langtag .rfc4646 s ↔ langtag .rfc5646 s :=
  and_congr_right fun _ => normal_iff _

/-- RFC 5646, Figure 1, both irregular and regular registrations.
Some regular grandfathered forms are also normal tags. -/
def grandfathered : List String :=
  ["en-gb-oed","i-ami","i-bnn","i-default","i-enochian","i-hak","i-klingon","i-lux",
   "i-mingo","i-navajo","i-pwn","i-tao","i-tay","i-tsu","sgn-be-fr","sgn-be-nl",
   "sgn-ch-de","art-lojban","cel-gaulish","no-bok","no-nyn","zh-guoyu","zh-hakka",
   "zh-min","zh-min-nan","zh-xiang"]

/-- RFC 4646 §2.1 permits a broader ABNF shape for the grandfathered
production. The special status of an actual registration is external. -/
def grandfatheredShape : Words → Prop
  | [] => False
  | first :: rest => token alpha 1 3 first ∧ 1 ≤ rest.length ∧ rest.length ≤ 2 ∧
      ∀ w ∈ rest, token alnum 2 8 w

def languageTagShape (v : Edition) (s : String) : Prop :=
  spelling s ∧ (normal v (parts s) ∨ privateUse (parts s) ∨
    match v with
    | .rfc4646 => grandfatheredShape (parts s)
    | .rfc5646 => s.toLower ∈ grandfathered)

/-- On a normal tag, the only singleton subtags before private use are
extension identifiers. Comparison is case insensitive. A one-character
subtag inside private use has no such significance. -/
def uniqueExtensions (s : String) : Prop :=
  (((parts s).takeWhile (· != ['x'])).filter (·.length == 1)).Nodup

/-- The RFC 4646 well-formed processor checks for repeated extension
singletons. The grandfathered branch requires actual registration in
an externally supplied snapshot. In particular §2.2.6 excludes a-value
although it matches the shape of a grandfathered registration.
RFC 5646 §2.2.9 moves uniqueness to the separate validity test. -/
def wellFormed (v : Edition) (registered : String → Prop) (s : String) : Prop :=
  match v with
  | .rfc4646 =>
    ((spelling s ∧ (normal v (parts s) ∨ privateUse (parts s))) ∨ registered s.toLower) ∧
      uniqueExtensions s
  | .rfc5646 => languageTagShape v s

private theorem lower_idem (c : Char) : c.toLower.toLower = c.toLower := by
  unfold Char.toLower
  split
  · next h =>
    rw [dif_neg]
    intro h2
    simp only [UInt32.le_iff_toNat_le,UInt32.toNat_add] at h h2
    simp at h h2
    omega
  · rfl

theorem lower (s : String) : s.toLower.toLower = s.toLower := by
  apply String.ext
  simp [String.toLower,String.toList_map,lower_idem]

theorem langtag_lower (v : Edition) (s : String) : langtag v s.toLower ↔ langtag v s := by
  simp [langtag,spelling,parts,lower]

theorem langtag_nonempty {v : Edition} {s : String} (h : langtag v s) : s ≠ "" :=
  fun eq => h.1.1 (by rw [eq]; apply String.ext; simp [String.toLower])

theorem langtag_noAt {v : Edition} {s : String} (h : langtag v s) : '@' ∉ s.toList := by
  intro mem
  have low : '@' ∈ s.toLower.toList := by
    rw [String.toLower,String.toList_map]
    exact List.mem_map.mpr ⟨'@',mem,rfl⟩
  have no : ¬ (alnum '@' ∨ '@' = '-') := by unfold alnum alpha digit; decide
  exact no (h.1.2 _ low)

theorem langtag_in_languageTagShape {v : Edition} {s : String} (h : langtag v s) :
    languageTagShape v s := ⟨h.1,.inl h.2⟩

#print axioms normal_iff
#print axioms langtag_iff
#print axioms primary_length
#print axioms langtag_lower
#print axioms langtag_nonempty
#print axioms langtag_noAt
#print axioms langtag_in_languageTagShape

end L4Factoidal.RDF.Bcp47
