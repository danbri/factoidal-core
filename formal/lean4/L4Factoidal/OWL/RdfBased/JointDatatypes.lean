/-
OWL 2, second edition. A single map with all 33 standard names and
the normative facet names, relative to external lexical standards.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Datatype_Maps
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

An RDF interpretation and OWL conformance require separate proofs.
Standards for language tags, XSD regular
expressions, IRIs and XML are parameters. We use the XML 1.0 character
repertoire and the reference floating-point rounding rule.
-/
import L4Factoidal.OWL.TextFamilies
import L4Factoidal.OWL.BoundTransfer
import L4Factoidal.OWL.RdfBased.AssembledReference

namespace L4Factoidal.OWL.RdfBased.JointDatatypes
open L4Factoidal.RDF Spec2004 DS DS.BoundFacetSpaces Assembly

structure Options where
  tags : Strings.Tags
  patterns : AnyUri.Patterns
  filtering : PlainFacets.Filtering
  xml : XmlLiteral.Syntax

def encode (x : Strings.Value) : Time.Domain := .inl (.inl (Primitive.text x))

theorem raw (x y : Strings.Value) (eq : encode x = encode y) : x = y :=
  Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj eq)))

def real (v : Numeric.RealValue) : Time.Domain := .inl (Floating.real v)
def float (f : Floating.Format) (x : Floating.Value) : Time.Domain := .inl (Floating.encode f x)

variable (o : Options)

noncomputable def core : DatatypeMap Time.Domain :=
  TextFamilies.enrich o.tags o.patterns o.filtering (DirectMap.nat real) encode (Time.witness o.tags)

theorem preserves : Preserves (Time.witness o.tags) (core o) where
  name _ h := .inl h
  space _ h := by funext x; simp only [core,TextFamilies.enrich,if_pos h]
  lexical _ h := by funext x; simp only [core,TextFamilies.enrich,if_pos h]
  arguments _ h := by funext f x; simp only [core,TextFamilies.enrich,if_pos h]
  test _ h := by simp only [core,TextFamilies.enrich,if_pos h]

theorem agrees : Floating.Agrees (core o) float real ∧ Time.Agrees (core o) Time.encode ∧
    ∃ b, BooleanSemantics.Agrees (core o) b := by
  obtain ⟨b,hb⟩ := (Time.primitive_agreement o.tags Floating.reference).booleans
  obtain ⟨f,t,h⟩ := (preserves o).transfer (Time.floating_agreement o.tags) (Time.agrees o.tags) hb
  exact ⟨f,t,b,h⟩

noncomputable def strings : Strings.Laws (core o) :=
  TextFamilies.strings _ _ _ _ _ _ raw

theorem coreNames (u : WfIri) : (core o).names u ↔ Initial u := by
  change Ordinary u ∨ TextFamilies.Textual u ↔ _
  simp only [Ordinary,TextFamilies.Textual,Initial,or_assoc]

theorem coreCoverage : (core o).Coverage := by
  obtain ⟨floating,time,_,boolean⟩ := agrees o
  constructor
  · rintro u (hu | hu) f
    · exact facets floating time boolean u hu f
    · have arg := TextFamilies.arg_iff o.patterns (DirectMap.nat real) encode hu f
      simpa only [core,TextFamilies.enrich,if_neg (TextFamilies.apart hu)] using arg
  · intro u f x hx
    rcases (core o).facet_name hx with hu | hu
    · exact arguments floating time boolean hu hx
    · simp only [core,TextFamilies.enrich,if_neg (TextFamilies.apart hu)] at hx
      rcases TextFamilies.arguments _ _ _ hx with ⟨k,rfl⟩ | ⟨s,hs,rfl⟩
      · exact ⟨RL.xsdNonNegativeInteger,(DirectMap.nonnegative floating.real _).mpr ⟨k,rfl⟩⟩
      · exact ⟨xsdString,((strings o).space (.inl rfl)).mpr
          ⟨_,Strings.Space.string_iff.mpr ⟨s,hs,rfl⟩,rfl⟩⟩

noncomputable def input : Input (core o) where
  names := coreNames o
  coverage := coreCoverage o
  real := real
  numeric := (agrees o).1.real
  strings := strings o
  raw := raw

abbrev Domain := Input.Domain Time.Domain o.xml

noncomputable def direct : DatatypeMap (Domain o) :=
  (input o).joint o.patterns o.xml

theorem standard (u : WfIri) : (direct o).names u ↔ u ∈ VocabularyTables.datatypeNames :=
  ((input o).standard o.patterns o.xml u).trans (DirectMap.standard_iff u)

theorem coverage : (direct o).Coverage :=
  (input o).jointCoverage o.patterns o.xml

theorem inclusion : (core o).Embedding (direct o) (Input.embed o.xml) :=
  (input o).inclusion o.patterns o.xml

theorem numeric : Numeric.Agrees (direct o) (Input.embed o.xml ∘ real) :=
  (agrees o).1.real.lift (inclusion o)

theorem floating : Floating.Agrees (direct o) (fun f => Input.embed o.xml ∘ float f)
    (Input.embed o.xml ∘ real) :=
  (agrees o).1.lift (inclusion o)

theorem time : Time.Agrees (direct o) (Input.embed o.xml ∘ Time.encode) :=
  (agrees o).2.1.lift (inclusion o)

theorem boolean : ∃ b, BooleanSemantics.Agrees (direct o) b := by
  obtain ⟨b,hb⟩ := (agrees o).2.2
  exact ⟨_,hb.lift (inclusion o)⟩

theorem binary : Binary.Laws (direct o) (Input.embed o.xml ∘ DirectMap.nat real)
    (Input.bytes o.xml) :=
  (input o).binaryLaws o.patterns o.xml

variable (iri : WfIri → Prop) (tag : String → Prop) (r : Reading)

noncomputable def source : DirectReference.Source (direct o) :=
  (input o).source o.patterns o.xml iri tag

theorem xml : XmlLiteral.Laws o.xml ((source o iri tag).excluded r) (direct o) :=
  (input o).xml o.patterns o.xml iri tag r

noncomputable def rdf : Rdf2004.Specification (Domain o) :=
  DirectReference.spec (source o iri tag) r (xml o iri tag r)

theorem entry {t : WfIri} {d : DatatypeMaps.Datatype (Domain o)} :
    (rdf o iri tag r).map t = some d ↔
      t ∈ VocabularyTables.datatypeNames ∧ DirectMap.meaning (direct o) t = d := by
  exact (DirectReference.mapped (source o iri tag) r (xml o iri tag r)).trans
    (and_congr (standard o t) Iff.rfl)

#print axioms agrees
#print axioms coreCoverage
#print axioms standard
#print axioms coverage
#print axioms inclusion
#print axioms numeric
#print axioms floating
#print axioms time
#print axioms boolean
#print axioms binary
#print axioms source
#print axioms xml
#print axioms entry
end L4Factoidal.OWL.RdfBased.JointDatatypes
