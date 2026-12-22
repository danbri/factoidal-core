/-
Controls on the assembled OWL 2 datatype map (§§4.3, 4.6).
The tests use the same carrier for Direct and RDF-Based meanings.
Tag grammar, language filtering, patterns and XML remain parameters.
-/
import L4Factoidal.OWL.RdfBased.JointDatatypes

namespace L4Factoidal.OWL.RdfBased.JointDatatypes.StringTests
open L4Factoidal.RDF Spec2004 DS Assembly Struct.DL.DatatypeVocabulary

variable (o : Options)

def stringValue (v : Strings.Value) : Domain o := Input.embed o.xml (encode v)
def uriValue (s : String) : Domain o := .inl (.inl (.inr s))

private theorem derived {u : WfIri} (hu : DerivedStrings.Named u) (s : String) :
    (direct o).lexical u s =
      if DerivedStrings.Valid u s then some (stringValue o (.text s)) else none := by
  have textual : TextFamilies.Textual u := .inr hu.1
  rw [(inclusion o).lexical (t := u) (.inr textual)]
  simp only [core,TextFamilies.enrich,if_neg (TextFamilies.apart textual),
    TextFamilies.lexical,if_pos hu]
  split <;> rfl

/-- All six derived string types, xsd:string itself and the
rdf:PlainLiteral spelling with trailing @ have one common value. -/
theorem shared :
    (∀ u : WfIri, XsdString u.val →
      (direct o).lexical u "a" = some (stringValue o (.text "a"))) ∧
    (direct o).lexical rdfPlainLiteral "a@" = some (stringValue o (.text "a")) := by
  let L := (strings o).lift (inclusion o)
  refine ⟨?_,L.value_plain (s := "a") (by decide)⟩
  intro u h
  by_cases eq : u = xsdString
  · subst u
    exact L.value_string (s := "a") (by decide)
  · have valid : DerivedStrings.Valid u "a" := by
      unfold DerivedStrings.Valid
      rcases h with e | e | e | e | e | e | e
      · exact (eq (Subtype.ext e)).elim
      all_goals rw [e]; decide
    rw [derived o ⟨h,eq⟩,if_pos valid]

/-- A leading space disqualifies a raw token but is preserved by
normalizedString. -/
theorem whitespace :
    (direct o).lexical ⟨xsd "token",rfl⟩ " a" = none ∧
    (direct o).lexical ⟨xsd "normalizedString",rfl⟩ " a" = some (stringValue o (.text " a")) := by
  constructor
  · rw [derived o (by decide),if_neg (by decide)]
  · rw [derived o (by decide),if_pos (by decide)]

theorem uri {s : String} (hs : Strings.Text s) :
    (direct o).lexical AnyUri.iri s = some (uriValue o s) := by
  have lift : ((input o).uri o.patterns).Embedding (direct o) (Sum.inl ∘ Sum.inl) := by
    unfold direct Input.joint
    apply ((input o).previousInc o.patterns).trans
    apply XmlLiteral.embedding
  have name : ((input o).uriFamily o.patterns).names AnyUri.iri := rfl
  rw [lift.lexical (t := AnyUri.iri) (.inr name)]
  unfold Input.uri
  rw [DatatypeMap.Family.new_lexical _ name]
  unfold Input.uriFamily
  rw [AnyUri.identity _ _ _ hs]
  rfl

theorem distinct_uri :
    (direct o).lexical AnyUri.iri "a" = some (uriValue o "a") ∧
    (direct o).lexical AnyUri.iri "a" ≠ (direct o).lexical xsdString "a" := by
  have hit := uri o (s := "a") (by decide)
  refine ⟨hit,?_⟩
  rw [hit,(shared o).1 _ (.inl rfl)]
  exact fun h => nomatch h

private def length : WfIri := ⟨xsd "length",rfl⟩
def bound (k : Nat) : Domain o := Input.embed o.xml (DirectMap.nat real k)

private theorem allowed {u : WfIri} (hu : TextFamilies.Textual u) (k : Nat) :
    (direct o).facetSpace u length (bound o k) := by
  apply ((inclusion o).facetSpace_apply (t := u) (.inr hu) length _).mpr
  simp only [core,TextFamilies.enrich,if_neg (TextFamilies.apart hu)]
  exact ⟨hu,.inl ⟨.inl rfl,k,rfl⟩⟩

private theorem cut (k : Nat) (v : Strings.Value) :
    (direct o).facet length (bound o k) (stringValue o v) ↔
      (PlainFacets.content v).length = k := by
  unfold bound stringValue
  rw [(inclusion o).facet]
  unfold core
  rw [TextFamilies.test _ _ _ _ _ _ raw (show ¬ Bound length.val by decide)]
  constructor
  · rintro (⟨j,eq,h⟩ | ⟨bad,_⟩ | ⟨bad,_⟩)
    · cases DirectMap.nat_injective (agrees o).1.real j k eq
      rcases h with ⟨_,h⟩ | ⟨bad,_⟩ | ⟨bad,_⟩
      · exact h
      · exact ((by decide : length.val ≠ xsd "minLength") bad).elim
      · exact ((by decide : length.val ≠ xsd "maxLength") bad).elim
    · exact ((by decide : length ≠ Pattern.iri) bad).elim
    · exact ((by decide : length ≠ PlainFacets.langRange) bad).elim
  · exact fun eq => .inl ⟨k,rfl,.inl ⟨rfl,eq⟩⟩

/-- Both admissible restrictions select exactly the content length.
For a tagged value the delimiter and tag contribute no characters. -/
theorem lengths {s tag : String} (hs : Strings.Text s) (ht : o.tags.langtag tag) (k : Nat) :
    (direct o).lexical xsdString s = some (stringValue o (.text s)) ∧
    (direct o).lexical rdfPlainLiteral (s ++ "@" ++ tag) =
      some (stringValue o (.tagged s tag.toLower)) ∧
    (direct o).facetSpace xsdString length (bound o k) ∧
    (direct o).facetSpace rdfPlainLiteral length (bound o k) ∧
    ((direct o).facetExtension xsdString length (bound o k) (stringValue o (.text s)) ↔
      s.length = k) ∧
    ((direct o).facetExtension rdfPlainLiteral length (bound o k)
      (stringValue o (.tagged s tag.toLower)) ↔ s.length = k) := by
  let L := (strings o).lift (inclusion o)
  have x : (direct o).lexical xsdString s = some (stringValue o (.text s)) := L.value_string hs
  have y : (direct o).lexical rdfPlainLiteral (s ++ "@" ++ tag) =
      some (stringValue o (.tagged s tag.toLower)) := L.value_tagged (t := tag) hs ht
  refine ⟨x,y,allowed o (.inr (.inl rfl)) k,allowed o (.inl rfl) k,?_,?_⟩
  · exact (and_iff_right ((direct o).lexical_mem x)).trans (cut o k _)
  · exact (and_iff_right ((direct o).lexical_mem y)).trans (cut o k _)

/-- Check the RDF datatype entity, lexical mapping and plain literal
together, for either reading of the RDF 2004 conditions. -/
theorem rdf_shared (absolute : WfIri → Prop) (tags : String → Prop) (r : Reading)
    {u : WfIri} {form : String}
    (spelling : (XsdString u.val ∧ form = "a") ∨ (u = rdfPlainLiteral ∧ form = "a@")) :
    ∃ d, (rdf o absolute tags r).data.entry u = some d ∧
      (rdf o absolute tags r).data.lexical d form =
        some ((rdf o absolute tags r).data.plain ⟨"a",none⟩) := by
  have hit : (direct o).lexical u form = some (stringValue o (.text "a")) := by
    rcases spelling with ⟨hu,rfl⟩ | ⟨rfl,rfl⟩
    · exact (shared o).1 u hu
    · exact (shared o).2
  have hu := (direct o).space_name ((direct o).lexical_mem hit)
  let S := source o absolute tags
  exact ⟨S.code u,S.entry.mpr ⟨hu,rfl⟩,(S.lexical hu form).trans hit⟩

#print axioms shared
#print axioms whitespace
#print axioms uri
#print axioms distinct_uri
#print axioms lengths
#print axioms rdf_shared
end L4Factoidal.OWL.RdfBased.JointDatatypes.StringTests
