import L4Factoidal.OWL.MappingAssignmentFailureCheck

/-! Positive checks exclude all parses. Negative checks only decline
this particular proof of failure. -/

namespace L4Factoidal.OWL.Mapping.AssignmentFailureCheck.Tests
open L4Factoidal.RDF

private def a : WfIri := ⟨"urn:example:a",rfl⟩
private def b : WfIri := ⟨"urn:example:b",rfl⟩
private def p : WfIri := ⟨"urn:example:p",rfl⟩
private def head := typeTriple (.bnode "ontology") owlOntology
private def cls (x : WfIri) := typeTriple (.iri x) owlClass
private def data (x : WfIri) := typeTriple (.iri x) rdfsDatatype
private def dp := typeTriple (.iri p) owlDatatypeProperty
private def op := typeTriple (.iri p) owlObjectProperty
private def ap := typeTriple (.iri p) owlAnnotationProperty
private def target (v : Term) : Triple := ⟨.iri p,rdfsRange,v⟩
private def equiv : Triple := ⟨.iri a,owlEquivalentClass,.iri b⟩
private def assertion : Triple := ⟨.iri a,p,.iri b⟩
private def importEdge : Triple := ⟨.bnode "ontology",owlImports,.iri b⟩
private def annotated (t : Triple) : List Triple :=
  [typeTriple (.bnode "frame") owlAxiom,
   ⟨.bnode "frame",owlAnnotatedSource,t.s.toTerm⟩,
   ⟨.bnode "frame",owlAnnotatedProperty,.iri t.p⟩,
   ⟨.bnode "frame",owlAnnotatedTarget,t.o⟩,
   ⟨.bnode "frame",rdfsComment,.literal (Literal.string "an annotation")⟩]

-- Reifying an equivalence does not declare either operand. Reifying
-- an actual declaration does contribute to Table 7.
#guard check ([head,equiv] ++ annotated equiv)
#guard check [head,cls a,equiv]
#guard check [head,data a,cls b,equiv]
#guard !check [head,cls a,cls b,equiv]
#guard !check [head,data a,data b,equiv]
#guard !check ([head,equiv,cls a] ++ annotated (cls b))
#guard !check [head,cls a,⟨.iri a,owlEquivalentClass,.iri owlThing⟩]
#guard !check [head,typeTriple (.iri owlEquivalentClass) owlAnnotationProperty,equiv]
#guard !check [head,typeTriple (.iri owlEquivalentClass) owlObjectProperty,equiv]

-- A class is not a data range. Assignment to a blank target needs
-- a supporting type triple in the initial graph.
private def blank := target (.bnode "range")
private def clsBlank := typeTriple (.bnode "range") owlClass
private def badRange := [head,dp,cls a,target (.iri a)]
#guard check badRange
#guard check (badRange.reverse ++ badRange)
#guard check [head,dp,blank,clsBlank]
#guard check [head,op,blank,typeTriple (.bnode "range") rdfsDatatype]
#guard check [head,op,blank]
#guard check [head,cls a,target (.iri a)]
#guard !check [head,dp,data a,target (.iri a)]
#guard !check [head,op,cls a,target (.iri a)]
#guard !check [head,ap,target (.iri a)]
#guard !check [head,dp,blank,typeTriple (.bnode "range") rdfsDatatype]
#guard !check [head,dp,blank,typeTriple (.bnode "range") owlDataRange]
#guard !check [head,op,blank,typeTriple (.bnode "range") owlRestriction]
#guard !check [head,op,blank,clsBlank]
#guard !check [head,dp,target (.iri L4Factoidal.OWL.DS.rdfsLiteral)]

-- Ordinary predicates may be built in, declared directly, or obtained
-- from compatibility rewrites. Imports put the graph outside this check.
#guard check [head,assertion]
#guard !check [head,op,assertion]
#guard !check [head,ap,assertion]
#guard !check [head,typeTriple (.iri p) owlSymmetricProperty,assertion]
#guard !check [head,typeTriple (.iri p) owlOntologyProperty,assertion]
#guard !check [head,⟨.iri a,rdfsComment,.literal (Literal.string "text")⟩]
#guard !check [head,assertion,importEdge]
#guard !check [head,equiv,importEdge]
#guard !check [head,⟨.bnode "x",p,.iri b⟩]
#guard !check []

example {fetch : WfIri → Option GraphDen} {o : StructuralOntology} :
    ¬ Maps fetch (.ofList badRange) (fun _ _ => False) o :=
  sound (by decide)

end L4Factoidal.OWL.Mapping.AssignmentFailureCheck.Tests
