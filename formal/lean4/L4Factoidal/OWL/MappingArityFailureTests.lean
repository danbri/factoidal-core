/-
Client tests for the OWL 2 DL structural arity obstruction. A positive
result excludes DL membership. A negative result leaves membership open.
Source graphs are slices of the W3C OWL tests in third_party/testing/owl/all.rdf.
-/
import L4Factoidal.OWL.CheckedMappingArity

namespace L4Factoidal.OWL.Mapping.ArityFailureCheck.Tests
open L4Factoidal.RDF

-- WebOnt-I5.26-009 conclusion. The restriction and the object of
-- owl:equivalentClass refer to the same blank node.
private def p : WfIri := ⟨"http://www.w3.org/2002/03owlt/I5.26/premises009#p",rfl⟩
private def one : WfLiteral :=
  ⟨⟨"1",⟨"http://www.w3.org/2001/XMLSchema#int",rfl⟩,none,none⟩,rfl⟩
private def header := typeTriple (.bnode "ont") owlOntology
private def restriction : List Triple := [header,typeTriple (.iri p) owlObjectProperty,
  typeTriple (.bnode "n") owlRestriction,
  ⟨.bnode "n",owlOnProperty,.iri p⟩,
  ⟨.bnode "n",owlMinCardinality,.literal one⟩]
private def selfEdge : Triple := ⟨.bnode "n",owlEquivalentClass,.bnode "n"⟩
private def conclusion := selfEdge :: restriction

#guard check conclusion
#guard check (conclusion.reverse ++ conclusion)
#guard !check (⟨.bnode "n",owlEquivalentClass,.bnode "other"⟩ :: restriction)
#guard !check (⟨.bnode "n",rdfsSubClassOf,.bnode "n"⟩ :: restriction)

-- WebOnt-description-logic-206 premise, C40. Two list positions remain
-- distinct in RDF even when both refer to TOP. OWL structural equality
-- leaves just one distinct class expression in the intersection.
private def c40 : WfIri := ⟨"http://oiled.man.example.net/test#C40",rfl⟩
private def top : WfIri := ⟨"http://oiled.man.example.net/test#TOP",rfl⟩
private def equivalent : Triple := ⟨.iri c40,owlEquivalentClass,.bnode "b"⟩
private def intersection : List Triple := [typeTriple (.iri c40) owlClass,
  typeTriple (.iri top) owlClass,typeTriple (.bnode "b") owlClass,
  ⟨.bnode "b",owlIntersectionOf,.bnode "h"⟩]
private def cells (x y : Term) (endTerm : Term := .iri rdfNil) : List Triple :=
  [⟨.bnode "h",rdfFirst,x⟩,⟨.bnode "h",rdfRest,.bnode "t"⟩,
   ⟨.bnode "t",rdfFirst,y⟩,⟨.bnode "t",rdfRest,endTerm⟩]
private def testGraph (xs : List Triple) := equivalent :: (intersection ++ xs)
private def repeated := testGraph (cells (.iri top) (.iri top))
private def distinct := testGraph (cells (.iri top) (.iri c40))

#guard check repeated
#guard check (testGraph (cells (.bnode "shared") (.bnode "shared")))
#guard !check (testGraph (cells (.bnode "left") (.bnode "right")))
#guard check repeated.reverse
#guard check (repeated.reverse ++ repeated)
#guard !check distinct
#guard !check (distinct.reverse ++ distinct)
#guard !check (intersection ++ cells (.iri top) (.iri top))

-- Refuse to select a convenient path through competing or incomplete
-- descriptions. In particular, order must not decide between rdf:first values.
#guard !check (⟨.bnode "b",owlIntersectionOf,.bnode "alt"⟩ :: repeated)
#guard !check (⟨.bnode "b",owlComplementOf,.iri top⟩ :: repeated)
#guard !check (typeTriple (.bnode "b") rdfsDatatype :: repeated)
#guard !check (⟨.bnode "t",rdfFirst,.iri c40⟩ :: repeated)
#guard !check (repeated ++ [⟨.bnode "t",rdfFirst,.iri c40⟩])
#guard !check (⟨.bnode "h",rdfRest,.iri rdfNil⟩ :: repeated)
#guard !check (testGraph (cells (.iri top) (.iri top) (.bnode "h")))
#guard !check (testGraph (cells (.iri top) (.iri top) (.bnode "missing")))
#guard !check (testGraph (cells (.literal one) (.literal one)))

-- Imports and explicit rdf:List types lie outside the common sufficient
-- condition for the two readings of Mapping Table 5.
#guard !check (⟨.bnode "ont",owlImports,.iri p⟩ :: conclusion)
#guard !check (typeTriple (.bnode "h") rdfList :: repeated)

-- The predicate could instead receive an annotation or object property
-- assignment, including through an implicit or reified declaration.
#guard !check (typeTriple (.iri owlEquivalentClass) owlAnnotationProperty :: conclusion)
#guard !check (typeTriple (.iri owlEquivalentClass) owlObjectProperty :: repeated)
#guard !check (typeTriple (.iri owlEquivalentClass) owlTransitiveProperty :: repeated)
#guard !check (typeTriple (.iri owlEquivalentClass) owlOntologyProperty :: conclusion)
#guard !check (repeated ++ [typeTriple (.bnode "a") owlAxiom,
  ⟨.bnode "a",owlAnnotatedSource,.iri owlEquivalentClass⟩,
  ⟨.bnode "a",owlAnnotatedProperty,.iri rdfType⟩,
  ⟨.bnode "a",owlAnnotatedTarget,.iri owlObjectProperty⟩])
-- A blank object cannot be the value of a data property assertion.
#guard check (typeTriple (.iri owlEquivalentClass) owlDatatypeProperty :: repeated)

-- Exercise the connection to the graph condition in the kernel.
example : ArityFailure.Failure (.ofList conclusion) :=
  (check_iff conclusion).mp (by decide +kernel)

example : ArityFailure.Failure (.ofList repeated) :=
  (check_iff repeated).mp (by decide +kernel)

-- Exercise the two stages together, including the unused goal in a
-- consistency task. Use a real graph retrieval for every present role.
open CheckedStructure Profiles.Identification

private def root : WfIri := ⟨"urn:test:root",rfl⟩
private def doc (xs : List Triple) : Material :=
  let docs : FirstCheck.Documents := [(root,.ofList xs)]
  .graphs ⟨root,⟨some,FirstCheck.fetch docs⟩,docs,rfl⟩

private def inspect (r : FirstReading) (t : Conformance.Task) (prem goal : Material) :=
  ({} : Config).inspectDL t fun role => Material.observeDL r ⟨2,1⟩
    (match role with
     | .premise => prem
     | .conclusion => goal
     | _ => .missing)

private def both (f : FirstReading → Bool) := f .iriOrBlank && f .anyObject

#guard both fun r =>
  let out := inspect r .positive (doc [header]) (doc conclusion)
  !out.parsing && out.arity && out.toMappingReport.answer none == .unknown &&
    out.answer none == .error
#guard both fun r =>
  let out := inspect r .consistency (doc (header :: repeated)) .missing
  !out.parsing && out.arity && out.answer none == .error
#guard both fun r =>
  (inspect r .positive (doc (header :: repeated)) .missing).answer none == .error
#guard both fun r =>
  (inspect r .consistency (doc [header]) (doc conclusion)).answer none == .definite true
#guard both fun r =>
  (inspect r .negative (doc [header]) (doc conclusion)).answer none == .unknown
#guard both fun r =>
  let out := inspect r .consistency (doc []) .missing
  out.parsing && !out.arity && out.answer none == .error
#guard both fun r =>
  !(inspect r .consistency (doc (header :: distinct)) .missing).arity

end L4Factoidal.OWL.Mapping.ArityFailureCheck.Tests
