/-
Table 5.8 controls on projected RDF resource graphs. Check both
coordinates of the statement and keep copied goals in the same graph.
-/
import L4Factoidal.OWL.RdfBased.JointRangeCheck

namespace L4Factoidal.OWL.RdfBased.JointRangeCheck.Tests
open L4Factoidal.RDF Spec2004 RL

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def rng (d : WfIri) : Triple := ⟨.iri p,rdfsRange,.iri d⟩
private def prop (t : WfIri) : Triple := ⟨.iri t,rdfType,.iri RDFS.rdfProperty⟩
private def sub : Triple := ⟨.iri p,rdfsSubPropertyOf,.iri q⟩
private def header : List Triple :=
  [⟨.bnode "o",rdfType,.iri VocabularyTables.owlOntology⟩,
   ⟨.iri p,rdfType,.iri owlDatatypeProperty⟩]

private def pair := [rng xsdShort,rng xsdUnsignedInt]
private def zero := [rng xsdNonNegativeInteger,rng xsdNonPositiveInteger]
private def empty := [prop p,rng xsdInteger,rng xsdString,prop q]

-- One range supplies both endpoints, or two ranges intersect.
#guard check (header ++ [rng xsdByte]) (header ++ [rng xsdShort])
#guard check (header ++ pair) (header ++ [rng xsdUnsignedShort])
#guard check (header ++ zero) (header ++ [rng xsdShort])
#guard check (pair.reverse ++ pair) [rng xsdUnsignedShort,rng xsdUnsignedShort]
#guard check [rng xsdUnsignedLong,rng xsdByte] [rng xsdUnsignedByte]
#guard check [rng xsdUnsignedLong] [rng xsdInteger]
#guard !check [rng xsdShort] [rng xsdUnsignedByte]
#guard !check [rng xsdUnsignedInt] [rng xsdUnsignedShort]
#guard !check [rng xsdShort,{rng xsdUnsignedInt with s := .iri q}] [rng xsdUnsignedShort]
#guard !check [rng xsdShort,rng xsdUnsignedInt] [rng xsdUnsignedByte]
#guard !check zero [rng xsdPositiveInteger]
#guard !check zero [rng xsdNegativeInteger]
#guard !check pair [rng xsdUnsignedShort,prop q]
#guard !check pair [rng xsdShort]
#guard !check pair []
#guard !check (⟨.iri q,p,.literal (Literal.string "extra")⟩ :: pair) [rng xsdUnsignedShort]

-- Empty intersection entails a subproperty edge to a known property.
#guard check empty [prop p,sub]
#guard check (empty.reverse ++ empty) [sub,prop p,sub]
#guard check [rng xsdString,rng xsdByte,prop q] [sub]
#guard !check [rng xsdInteger,rng xsdString] [sub]
#guard !check [rng xsdString,prop q] [sub]
#guard !check [rng xsdInteger,prop q] [sub]
#guard !check (pair ++ [prop q]) [sub]
#guard !check empty [⟨.iri q,rdfsSubPropertyOf,.iri p⟩]

theorem endpoints (z : Int) (lo : DS.Numeric.inBounds xsdUnsignedInt z)
    (hi : DS.Numeric.inBounds xsdShort z) : DS.Numeric.inBounds xsdUnsignedShort z :=
  (between_sound (a := xsdUnsignedInt) (b := xsdShort) (c := xsdUnsignedShort)
    (by decide +kernel)).2.2.2 z lo hi

#print axioms endpoints
#print axioms sound
end L4Factoidal.OWL.RdfBased.JointRangeCheck.Tests
