/-
Sufficient lexical checks for the joint OWL 2 datatype map.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Datatype_Maps
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#dtype_interp

This client checks the original lexical form. It makes no choice of
language-tag grammar, XML syntax, pattern language or RDF reading.
Failure gives no semantic verdict. In particular, the floating-point
reader can decline a valid input because of its exponent budget.
-/
import L4Factoidal.OWL.RdfBased.JointDatatypes
import L4Factoidal.OWL.NumericCode
import L4Factoidal.OWL.TimeCode
import L4Factoidal.OWL.FloatingReader

namespace L4Factoidal.OWL.RdfBased.JointReadable
open L4Factoidal.RDF Spec2004 DS JointDatatypes
open Struct.DL.DatatypeVocabulary (Instant RealFamily)

/-! ## Checks independent of external lexical parameters -/

/-- In rdf:PlainLiteral a final @ with no tag is independent of BCP 47. -/
private def plain (s : String) : Bool :=
  let text := String.ofList s.toList.dropLast
  decide (s = text ++ "@" ∧ Strings.Text text)

private def readable (u : WfIri) (s : String) : Bool :=
  if u = xsdString then decide (Strings.Text s)
  else if u = xsdBoolean then (BooleanSemantics.lexical s).isSome
  else if RealFamily u.val then (Numeric.readLexical u s).isSome
  else if Instant u.val then (Time.readLexical u s).isSome
  else if (Floating.format u).isSome then (Floating.Reader.parse s).isSome
  else if u = rdfPlainLiteral then plain s
  else if DerivedStrings.Named u then decide (DerivedStrings.Valid u s)
  else if u = AnyUri.iri then decide (Strings.Text s)
  else false

def check (t : Typed) : Bool := readable t.datatype t.text

variable (o : Options)

private theorem uri {s : String} (hs : Strings.Text s) :
    ∃ x, (direct o).lexical AnyUri.iri s = some x := by
  have lift : ((input o).uri o.patterns).Embedding (direct o) (Sum.inl ∘ Sum.inl) := by
    unfold direct Assembly.Input.joint
    apply ((input o).previousInc o.patterns).trans
    apply XmlLiteral.embedding
  have name : ((input o).uriFamily o.patterns).names AnyUri.iri := rfl
  rw [lift.lexical (t := AnyUri.iri) (.inr name)]
  unfold Assembly.Input.uri
  rw [DatatypeMap.Family.new_lexical _ name]
  unfold Assembly.Input.uriFamily
  rw [AnyUri.identity _ _ _ hs]
  exact ⟨_,rfl⟩

private theorem plain_sound {s : String} (ok : plain s = true) :
    ∃ x, (direct o).lexical rdfPlainLiteral s = some x := by
  obtain ⟨eq,h⟩ := of_decide_eq_true ok
  rw [eq]
  let L := (strings o).lift (inclusion o)
  exact ⟨_,L.value_plain h⟩

private theorem direct_sound {u : WfIri} {s : String} (ok : readable u s = true) :
    ∃ x, (direct o).lexical u s = some x := by
  unfold readable at ok
  split at ok
  · subst u
    let L := (strings o).lift (inclusion o)
    exact ⟨_,L.value_string (of_decide_eq_true ok)⟩
  split at ok
  · subst u
    obtain ⟨b,hb⟩ := boolean o
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ok
    rw [hb.lexical_eq,hv]
    exact ⟨_,rfl⟩
  split at ok
  · rename_i hu
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp ok
    rw [Numeric.readLexical_eq] at hq
    have h := numeric o
    rw [(h.agreement u (h.name hu) hu).2.1]
    simp only [Numeric.fragment,hq,Option.map_some]
    exact ⟨_,rfl⟩
  split at ok
  · rename_i hu
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ok
    rw [Time.readLexical_eq] at hv
    have h := time o
    rw [(h.agreement u (h.name hu) hu).2.1]
    simp only [Time.fragment,hv,Option.map_some]
    exact ⟨_,rfl⟩
  split at ok
  · rename_i hu
    obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp hu
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ok
    have h := floating o
    rw [Floating.format_eq_some.mp hf,(h.agreement _ (h.name f) ⟨_,Floating.format_iri f⟩).2.1]
    simp only [Floating.fragment,Floating.format_iri,Option.bind_some,Floating.Rule.lexical,
      Floating.Reader.sound hv,Option.map_some]
    exact ⟨_,rfl⟩
  split at ok
  · subst u
    exact plain_sound o ok
  split at ok
  · rename_i hu
    have named : (core o).names u := .inr (.inr hu.1)
    rw [(inclusion o).lexical named]
    have lex : (core o).lexical u s = some (encode (.text s)) :=
      (TextFamilies.derived o.tags o.patterns o.filtering (DirectMap.nat real) encode
        (Time.witness o.tags) hu s _).mpr ⟨of_decide_eq_true ok,rfl⟩
    rw [lex]
    exact ⟨_,rfl⟩
  split at ok
  · subst u
    exact uri o (of_decide_eq_true ok)
  contradiction

theorem direct_check {t : Typed} (ok : check t = true) :
    ∃ x, (direct o).lexical t.datatype t.text = some x := direct_sound o ok

/-- The same checked form has a datatype entity and a lexical value
on the RDF side for every choice of the map's external parameters. -/
theorem sound (iri : WfIri → Prop) (tag : String → Prop) (r : Reading)
    {t : Typed} (ok : check t = true) :
    ∃ d x, (rdf o iri tag r).data.entry t.datatype = some d ∧
      (rdf o iri tag r).data.lexical d t.text = some x := by
  obtain ⟨x,hx⟩ := direct_check o ok
  have name := (direct o).space_name ((direct o).lexical_mem hx)
  let S := source o iri tag
  exact ⟨S.code t.datatype,x,S.entry.mpr ⟨name,rfl⟩,(S.lexical name t.text).trans hx⟩

#print axioms direct_check
#print axioms sound
end L4Factoidal.OWL.RdfBased.JointReadable
