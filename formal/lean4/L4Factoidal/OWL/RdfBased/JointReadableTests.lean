/-
Joint OWL 2 datatype map. These controls exercise lexical checks on
RDF 2004 typed literals, before any interpretation of an RDF graph.
-/
import L4Factoidal.OWL.RdfBased.JointReadable

namespace L4Factoidal.OWL.RdfBased.JointReadable.Tests
open L4Factoidal.RDF Spec2004 DS
open Struct.DL.DatatypeVocabulary (xsd)

theorem string_iff (s : String) : check ⟨s,xsdString⟩ = true ↔ Strings.Text s := by
  change decide (Strings.Text s) = true ↔ _
  exact decide_eq_true_iff

-- Raw strings and derived string types retain their actual whitespace.
#guard check ⟨"",xsdString⟩
#guard check ⟨"a\tβ",xsdString⟩
#guard !check ⟨"\x00",xsdString⟩
#guard check ⟨" a",⟨xsd "normalizedString",rfl⟩⟩
#guard !check ⟨" a",⟨xsd "token",rfl⟩⟩
#guard check ⟨"a b",⟨xsd "token",rfl⟩⟩
#guard check ⟨"en-GB",⟨xsd "language",rfl⟩⟩
#guard check ⟨"p:x",⟨xsd "Name",rfl⟩⟩
#guard !check ⟨"p:x",⟨xsd "NCName",rfl⟩⟩
#guard check ⟨"x",⟨xsd "NCName",rfl⟩⟩
#guard check ⟨"9",⟨xsd "NMTOKEN",rfl⟩⟩
#guard check ⟨"@",rdfPlainLiteral⟩
#guard check ⟨"a@b@",rdfPlainLiteral⟩
#guard !check ⟨"a",rdfPlainLiteral⟩
#guard check ⟨"../example",AnyUri.iri⟩

-- Exact numeric spellings and datatype bounds.
#guard ["true","false","1","0"].all (fun s => check ⟨s,xsdBoolean⟩)
#guard !check ⟨"True",xsdBoolean⟩
#guard check ⟨"+01/003",Numeric.rationalIRI⟩
#guard !check ⟨"1/0",Numeric.rationalIRI⟩
#guard !check ⟨"1",Numeric.realIRI⟩
#guard check ⟨"-.125",xsdDecimal⟩
#guard !check ⟨"2E1",xsdDecimal⟩
#guard check ⟨"-0000",RL.xsdNonNegativeInteger⟩
#guard !check ⟨"-1",RL.xsdNonNegativeInteger⟩
#guard check ⟨"+001",⟨xsd "positiveInteger",rfl⟩⟩
#guard !check ⟨"0",⟨xsd "positiveInteger",rfl⟩⟩
#guard check ⟨"-128",⟨xsd "byte",rfl⟩⟩
#guard !check ⟨"-129",⟨xsd "byte",rfl⟩⟩
#guard check ⟨"18446744073709551615",⟨xsd "unsignedLong",rfl⟩⟩
#guard !check ⟨"18446744073709551616",⟨xsd "unsignedLong",rfl⟩⟩
#guard check ⟨"18446744073709551616",xsdInteger⟩
#guard !check ⟨"1.0",xsdInteger⟩
#guard check ⟨"NaN",Floating.Format.single.iri⟩
#guard !check ⟨"+NaN",Floating.Format.single.iri⟩
#guard check ⟨"2E1",Floating.Format.double.iri⟩

-- The offset is required on a dateTimeStamp. Calendar validity matters.
#guard check ⟨"2000-02-29T00:00:00",Time.dateTime⟩
#guard !check ⟨"1900-02-29T00:00:00",Time.dateTime⟩
#guard !check ⟨"2000-02-29T00:00:00",Time.dateTimeStamp⟩
#guard check ⟨"2000-02-29T00:00:00Z",Time.dateTimeStamp⟩

-- These are refusals, without any negative claim about readability.
#guard !check ⟨"1e4097",Floating.Format.double.iri⟩
#guard !check ⟨"hello@en",rdfPlainLiteral⟩
#guard !check ⟨"<x></x>",rdfXMLLiteral⟩
#guard !check ⟨"1",⟨"urn:example:unknown",rfl⟩⟩

/-- Cardinalities in RDF/XML can use different lexical spellings.
This conclusion needs no choice of XML, language or IRI grammar. -/
theorem cardinality (o : JointDatatypes.Options) (iri : WfIri → Prop)
    (tag : String → Prop) (r : Reading) :
    ∃ d x, (JointDatatypes.rdf o iri tag r).data.entry RL.xsdNonNegativeInteger = some d ∧
      (JointDatatypes.rdf o iri tag r).data.lexical d "+005" = some x :=
  sound o iri tag r (t := ⟨"+005",RL.xsdNonNegativeInteger⟩) (by decide +kernel)

#print axioms string_iff
#print axioms cardinality
end L4Factoidal.OWL.RdfBased.JointReadable.Tests
