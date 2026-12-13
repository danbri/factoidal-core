/-
RDF Schema 1.1 §5.1.5, RDF 1.2 Schema §5.1.6.
https://www.w3.org/TR/2014/REC-rdf-schema-20140225/#ch_containermembershipproperty

The suffix is the decimal representation of an integer greater than zero
with no leading zeros. State the language [1-9][0-9]* directly, so testing
whether to instantiate an axiom never requires building a large integer.
Only callers asking for the ordinal need the conversion.
-/
import L4Factoidal.RDF.Terms
import Std.Data.String.ToNat

namespace L4Factoidal.RDF

def rdfNamespace : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"

def rdfMemberIriStr (n : String) : String := rdfNamespace ++ "_" ++ n

def memberIri (n : Nat) : String := rdfMemberIriStr (toString n)

/-- The alphabet is ASCII decimal digits (Lean's `Char.isDigit`). -/
def PositiveDecimal (digits : List Char) : Prop :=
  ∃ first rest, digits = first :: rest ∧ first ≠ '0' ∧ ∀ d ∈ digits, d.isDigit = true

/-- The infinite family occurring in the RDF and RDFS axiomatic triples. -/
def IsRdfMemberIri (i : WfIri) : Prop :=
  ∃ n : String, i.val = rdfMemberIriStr n ∧ PositiveDecimal n.toList

private def decimalDigits (digits : List Char) : Bool :=
  match digits with
  | [] => false
  | d :: _ => d != '0' && digits.all Char.isDigit

/-- Conformance. Says: the digit test recognises precisely [1-9][0-9]*.
Does not say: the input has an RDF namespace. -/
private theorem decimalDigits_iff (digits : List Char) :
    decimalDigits digits = true ↔ PositiveDecimal digits := by
  cases digits <;> simp [decimalDigits, PositiveDecimal, List.all_eq_true]

/-- The recogniser shared by the closure and collection reader. -/
def memberDigits? (s : String) : Option (List Char) :=
  let pre := rdfNamespace ++ "_"
  if s.startsWith pre then
    let ds := s.toList.drop pre.length
    if decimalDigits ds then some ds else none
  else none

/-- Invariant. Says: a successful match consumes exactly the prefix and the numeral.
Does not say: the prefix is the RDF one. -/
private theorem digits_iff (pre s : String) (ds : List Char) :
    (if s.startsWith pre then
       if decimalDigits (s.toList.drop pre.length) then some (s.toList.drop pre.length)
       else none
     else none) = some ds ↔
      s.toList = pre.toList ++ ds ∧ PositiveDecimal ds := by
  constructor
  · split
    · rename_i hp
      obtain ⟨tail, ht⟩ := String.startsWith_string_iff.mp hp
      rw [← ht, ← String.length_toList, List.drop_left]
      split
      · rename_i hd
        intro he
        obtain rfl := Option.some.inj he
        exact ⟨rfl, (decimalDigits_iff _).mp hd⟩
      · simp
    · simp
  · rintro ⟨he, hd⟩
    have hp : s.startsWith pre = true := String.startsWith_string_iff.mpr ⟨ds, he.symm⟩
    rw [if_pos hp, he, ← String.length_toList, List.drop_left, if_pos ((decimalDigits_iff _).mpr hd)]

/-- Conformance. Says: the recognised suffix reconstructs the full IRI, and conversely.
Does not say: the ordinal has been evaluated. -/
theorem memberDigits_iff (s : String) (ds : List Char) :
    memberDigits? s = some ds ↔
      s = rdfMemberIriStr (String.ofList ds) ∧ PositiveDecimal ds := by
  refine (digits_iff (rdfNamespace ++ "_") s ds).trans ?_
  simp only [← String.toList_inj, rdfMemberIriStr, String.toList_append, String.toList_ofList]

/-- Conformance. Says: the recogniser decides the §5.1.5 family.
Does not say: a graph includes the property. -/
theorem memberDigits_isSome_iff (i : WfIri) :
    (memberDigits? i.val).isSome = true ↔ IsRdfMemberIri i := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨ds, h⟩
    obtain ⟨he, hd⟩ := (memberDigits_iff _ _).mp h
    exact ⟨_, he, by simpa only [String.toList_ofList] using hd⟩
  · rintro ⟨n, he, hd⟩
    exact ⟨n.toList, (memberDigits_iff _ _).mpr ⟨by simpa using he, hd⟩⟩

/-- The ordinal of an RDF container membership property. The lexical gate
also excludes the internal underscores accepted by Lean's numeral parser. -/
def memberOrdinal? (iri : String) : Option Nat :=
  (memberDigits? iri).bind (fun ds => (String.ofList ds).toNat?)

/-- Conformance. Says: the reader returns a number exactly for §5.1.5 IRIs.
Does not say: anything about the arithmetic value of that number. -/
theorem memberOrdinal_isSome_iff (i : WfIri) :
    (memberOrdinal? i.val).isSome = true ↔ IsRdfMemberIri i := by
  rw [← memberDigits_isSome_iff, memberOrdinal?]
  cases h : memberDigits? i.val with
  | none => simp
  | some ds =>
    obtain ⟨_, first, rest, rfl, _, hd⟩ := (memberDigits_iff _ _).mp h
    simp only [Option.bind_some, String.isSome_toNat?, Option.isSome_some, iff_true]
    apply String.isNat_of_isDigit
    · intro he
      have he' := congrArg String.toList he
      simp at he'
    · simpa using hd

#print axioms memberDigits_isSome_iff
#print axioms memberOrdinal_isSome_iff

end L4Factoidal.RDF
