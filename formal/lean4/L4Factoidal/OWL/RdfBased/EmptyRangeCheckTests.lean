/-
Controls on domain and range model certificates. A failed check
rejects only the proposed model choices.
-/
import L4Factoidal.OWL.RdfBased.EmptyRangeCheck

namespace L4Factoidal.OWL.RdfBased.EmptyRangeCheck.Tests
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck VocabularyTables

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def c : WfIri := ⟨"urn:c",rfl⟩
private def rng (d : WfIri) : Triple := ⟨.iri p,rdfsRange,.iri d⟩
private def prop (t : WfIri) : Triple := ⟨.iri t,rdfType,.iri RDFS.rdfProperty⟩
private def decl : Triple := ⟨.iri p,rdfType,.iri owlDatatypeProperty⟩
private def header : Triple := ⟨.bnode "o",rdfType,.iri owlOntology⟩
private def ranges := [prop p,rng xsdInteger,rng xsdString,prop q]
private def pair := [header,decl,rng xsdShort,rng xsdUnsignedInt]

-- Membership in several domains or ranges imposes no existential
-- requirement on the property extension.
#guard check [header,decl,rng xsdByte]
#guard check [header,decl,rng xsdShort]
#guard check pair
#guard check [header,decl,rng xsdNonNegativeInteger,rng xsdNonPositiveInteger]
#guard check ranges
#guard check (ranges.reverse ++ ranges)
#guard check [decl,rng xsdString,⟨.iri p,rdfsDomain,.iri xsdInteger⟩]
#guard check [decl,rng RDFS.rdfsLiteral,⟨.iri p,rdfType,.iri owlFunctionalProperty⟩]
#guard check [decl,rng DS.rdfPlainLiteral,⟨.iri p,rdfsDomain,.iri c⟩,⟨.iri c,rdfType,.iri owlClass⟩]
#guard check [decl,rng c,⟨.iri c,rdfType,.iri RDFS.rdfsDatatype⟩]
#guard check [decl,rng c,⟨.iri c,rdfType,.iri owlClass⟩,⟨.iri c,owlDisjointWith,.iri c⟩]
#guard check [decl,rng xsdInteger,⟨.iri xsdInteger,rdfType,.iri owlDataRange⟩]
#guard check [⟨.iri owlBottomObjectProperty,rdfsDomain,.iri xsdString⟩]
#guard check [⟨.bnode "p",rdfsRange,.iri xsdShort⟩,⟨.bnode "p",rdfType,.iri owlObjectProperty⟩]

-- A single assignment must work for all roles and occurrences.
#guard !check (⟨.iri c,p,.iri q⟩ :: ranges)
#guard !check (⟨.iri p,rdfType,.iri owlReflexiveProperty⟩ :: pair)
#guard !check [decl,rng p]
#guard !check [decl,rng owlBottomDataProperty]
#guard !check [⟨.iri owlTopObjectProperty,rdfsDomain,.iri xsdInteger⟩]
#guard !check [⟨.iri rdfFirst,rdfsRange,.iri xsdByte⟩]
#guard !check [⟨.bnode "p",rdfsRange,.iri xsdShort⟩,⟨.bnode "p",rdfType,.iri owlClass⟩]
#guard !check [decl,⟨.iri p,rdfsRange,.literal (Literal.string "integer")⟩]
#guard !check [decl,rng ⟨"urn:bad space",rfl⟩]

theorem disjoint_ranges {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Reading) (multiple : Bool) :
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 ranges (by decide +kernel)) :=
  consistent xml tag r multiple (xs := ranges) (by decide +kernel) (by decide +kernel)

#print axioms disjoint_ranges
#print axioms consistent
end L4Factoidal.OWL.RdfBased.EmptyRangeCheck.Tests
