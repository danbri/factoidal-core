/-
OWL 2 Structural Specification (2012) §§3.7 and 5.8.1.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

Functional-Style Syntax client checks. The two catalogue texts
below are the XML-unescaped values in third_party/testing/owl/all.rdf.
A missing diagnostic does not establish syntax or DL membership.
-/
import Init.Data.String.Lemmas.Pattern.Find.Char
import L4Factoidal.OWL.FunctionalCheck
import L4Factoidal.OWL.TypingKeyExample

namespace L4Factoidal.OWL.FunctionalCheck.Tests
open FS Struct

-- FS2RDF-no-builtin-prefixes-ar, fsPremiseOntology.
private def conflicting := "Prefix(: = <http://example.org/>)
  Prefix(xsd: = <http://example.org/>)
  Prefix(rdf: = <http://example.org/>)
  Prefix(rdfs: = <http://example.org/>)
  Prefix(owl: = <http://example.org/>)
  Ontology(
   SameIndividual(:a xsd:b rdf:c rdfs:d owl:e))"

#guard (parseOntology conflicting).isSome
#guard inspect .strict conflicting == some .names
#guard inspect .tolerant conflicting == some .names

-- New-Feature-Keys-007, fsNonConclusionOntology.
def keys := "Prefix( : = <http://example.org/> )

Ontology(
  ClassAssertion( :Man :Peter )
)"

#guard inspect .strict keys == some .typing
#guard inspect .tolerant keys == some .typing

-- Adding the declaration repairs §5.8.1. An unresolved import can
-- supply it. Check that neither control is merely a failed parse.
private def repaired :=
  "Prefix(:=<http://example.org/>) Ontology(Declaration(Class(:Man)) ClassAssertion(:Man :Peter))"
private def imported :=
  "Prefix(:=<http://example.org/>) Ontology(Import(<urn:other>) ClassAssertion(:Man :Peter))"

#guard (parseOntology repaired).any fun o => (TypingCheck.check o).typed
#guard inspect .strict repaired == none
#guard inspect .tolerant repaired == none
#guard (parseOntology imported).any fun o =>
  !o.imports.isEmpty && !(TypingCheck.check o).typed
#guard inspect .strict imported == none
#guard inspect .tolerant imported == none

-- An explicit Table 2 binding leaves its expansion unchanged.
private def explicitOwl := "Prefix(owl:=<http://www.w3.org/2002/07/owl#>) Ontology()"
#guard inspect .strict explicitOwl == some .names
#guard inspect .tolerant explicitOwl == none

-- Check the header first. A coherent duplicate can pass the tolerant
-- name policy and still expose the missing declaration in the body.
private def duplicate := "Prefix(x:=<urn:a:>) Prefix(x:=<urn:a:>) Ontology(ClassAssertion(x:C x:i))"
private def conflict := "Prefix(x:=<urn:a:>) Prefix(x:=<urn:b:>) Ontology()"
#guard inspect .strict duplicate == some .names
#guard inspect .tolerant duplicate == some .typing
#guard inspect .strict conflict == some .names
#guard inspect .tolerant conflict == some .names

-- A prefix inside quoted text is not a header. Invalid escapes break
-- tokenisation, so even a preceding conflicting declaration is unavailable.
private def escaped :=
  "Ontology(Annotation(rdfs:comment \"\\\"Prefix(owl:=<urn:x:>)\\\" \\\\\") ClassAssertion(<urn:C> <urn:i>))"
private def badEscape :=
  "Prefix(owl:=<urn:x:>) Ontology(Annotation(rdfs:comment \"bad\\q\"))"
#guard Prefix.extract escaped == some []
#guard inspect .strict escaped == some .typing
#guard (Prefix.extract badEscape).isNone
#guard inspect .strict badEscape == none
#guard inspect .strict "Prefix(owl=<urn:x:>) Ontology()" == none
#guard inspect .strict "Prefix(owl:=<urn:x:>) Wrong()" == none
#guard inspect .strict "Ontology(ClassAssertion(unbound:Man unbound:Peter))" == none
#guard inspect .strict "Ontology(" == none
#guard inspect .strict "Prefix(owl:=<urn:x:>) Ontology(" == some .names

-- Use the kernel for the link to the structural example. The reader
-- calls String.splitOn, whose recursive equations require explicit
-- steps for the two abbreviated IRIs.

private def words : Array Tok :=
  #[.name "Prefix",.lp,.name ":",.eq,.iri "http://example.org/",.rp,
    .name "Ontology",.lp,.name "ClassAssertion",.lp,.name ":Man",.name ":Peter",.rp,.rp]

private theorem lexed : lex keys = some words := by decide +kernel
private theorem splitMan : ":Man".splitOn ":" = ["","Man"] := by
  change String.splitOnAux ":Man" ":" 0 0 0 [] = _
  rw [String.splitOnAux]
  change String.splitOnAux ":Man" ":" ⟨1⟩ ⟨1⟩ 0 [""] = _
  rw [String.splitOnAux]
  change String.splitOnAux ":Man" ":" ⟨1⟩ ⟨2⟩ 0 [""] = _
  rw [String.splitOnAux]
  change String.splitOnAux ":Man" ":" ⟨1⟩ ⟨3⟩ 0 [""] = _
  rw [String.splitOnAux]
  change String.splitOnAux ":Man" ":" ⟨1⟩ ⟨4⟩ 0 [""] = _
  rw [String.splitOnAux]
  rfl

private theorem splitPeter : ":Peter".splitOn ":" = ["","Peter"] := by
  change String.splitOnAux ":Peter" ":" 0 0 0 [] = _
  rw [String.splitOnAux]
  change String.splitOnAux ":Peter" ":" ⟨1⟩ ⟨1⟩ 0 [""] = _
  rw [String.splitOnAux]
  change String.splitOnAux ":Peter" ":" ⟨1⟩ ⟨2⟩ 0 [""] = _
  rw [String.splitOnAux]
  change String.splitOnAux ":Peter" ":" ⟨1⟩ ⟨3⟩ 0 [""] = _
  rw [String.splitOnAux]
  change String.splitOnAux ":Peter" ":" ⟨1⟩ ⟨4⟩ 0 [""] = _
  rw [String.splitOnAux]
  change String.splitOnAux ":Peter" ":" ⟨1⟩ ⟨5⟩ 0 [""] = _
  rw [String.splitOnAux]
  change String.splitOnAux ":Peter" ":" ⟨1⟩ ⟨6⟩ 0 [""] = _
  rw [String.splitOnAux]
  rfl

private def ps : PS := ⟨words,[("","http://example.org/")] ++ defaultPrefixes⟩

private theorem iriMan : parseIri ps 10 = some (TypingCheck.Keys007.man,11) := by
  simp only [parseIri, show ps.toks[10]? = some (.name ":Man") from rfl, splitMan]
  rfl

private theorem iriPeter : parseIri ps 11 = some (TypingCheck.Keys007.peter,12) := by
  simp only [parseIri, show ps.toks[11]? = some (.name ":Peter") from rfl, splitPeter]
  rfl

private theorem assertion : parseAxiom ps 8 = some (TypingCheck.Keys007.assertion,13) := by
  change (match parseCE ps (fuelFor ps) 10 with
    | none => none
    | some (c,j) => match parseIndividual ps j with
      | none => none
      | some (a,k) => (ps.expectRp k).map (fun e => (Axiom.classAssertion [] c a,e))) = _
  have ce : parseCE ps (fuelFor ps) 10 = some (.cls TypingCheck.Keys007.man,11) := by
    change parseCE ps (35+1) 10 = _
    rw [parseCE,iriMan]
  simp only [ce, parseIndividual, iriPeter]
  rfl

private theorem axioms : parseAxioms ps 15 8 [] = some ([TypingCheck.Keys007.assertion],13) := by
  rw [parseAxioms, assertion]
  rfl

private theorem prefixOk :
    parsePrefixes words (words.size+1) 0 [] = some ([("","http://example.org/")],6) :=
  by decide +kernel

private theorem state :
    ({toks := words, pfx := [("","http://example.org/")] ++ defaultPrefixes} : PS) = ps := rfl

private theorem start : ps.kwAt 6 = some ("Ontology",8) := rfl

/-- Reader correspondence.
Says: the reader produces exactly the ontology used in the §5.8.1
typing proof for this non-conclusion.
Does not say: the reader is complete for Functional-Style Syntax. -/
theorem keys_read : parseOntology keys = some TypingCheck.Keys007.functional := by
  have header : parseOptIri ps 8 = some (none,8) := by
    simp only [parseOptIri,PS.iriLike,show ps.toks[8]? = some (.name "ClassAssertion") from rfl,
      String.contains_char_eq]
    rfl
  have imps : parseImports ps (words.size+1) 8 [] = some ([],8) := rfl
  have anns : parseAnns ps (fuelFor ps) 8 [] = some ([],8) := rfl
  have axs : parseAxioms ps (words.size+1) 8 [] = some ([TypingCheck.Keys007.assertion],13) := axioms
  simp only [parseOntology,lexed,bind,Option.bind_some,prefixOk,state,start,header,
    Option.isSome_none,Bool.false_eq_true,↓reduceIte,imps,anns,axs]
  rfl

/-- Client diagnostic.
Says: the non-conclusion triggers the §5.8.1 diagnostic under both
prefix policies, by the structural typing theorem.
Does not say: the assertion is entailed by the premise. -/
theorem keys_diagnosis (mode : Prefix.Mode) : inspect mode keys = some .typing := by
  have extracted : Prefix.extract keys = some [("","http://example.org/")] := by
    simp only [Prefix.extract,lexed,bind,Option.bind_some,prefixOk,state,start]
    rfl
  refine (inspect_iff ..).mpr ⟨_,extracted,?_,_,keys_read,rfl,TypingCheck.Keys007.distinction.1⟩
  cases mode <;> decide +kernel

#print axioms keys_read
#print axioms keys_diagnosis

end L4Factoidal.OWL.FunctionalCheck.Tests
