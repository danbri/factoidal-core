/-
Controls for OWL 2 Mapping to RDF Graphs §§3.1.2 and 3.2.1–3.
The final graph here is the input for expression parsing.
-/
import L4Factoidal.OWL.MappingPrepareCheck

namespace L4Factoidal.OWL.Mapping.PreparationTests
open L4Factoidal.RDF Struct

private def a : WfIri := ⟨"urn:document", rfl⟩
private def b : WfIri := ⟨"urn:other", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def root : Subject := .iri a
private def head : Triple := typeTriple root owlOntology
private def other : Triple := typeTriple (.iri b) owlOntology
private def importsB : Triple := ⟨root, owlImports, .iri b⟩
private def link : Triple := ⟨root, p, .iri b⟩
private def oldAP : Triple := typeTriple (.iri p) owlOntologyProperty
private def ap : Triple := typeTriple (.iri p) owlAnnotationProperty
private def redundant : Triple := typeTriple (.iri p) rdfProperty

-- Missing, competing and malformed headers are separate failure modes.
#guard (prepare []).isNone
#guard (prepare [link, ap]).isNone
#guard (prepare [head, other]).isNone
#guard (prepare [head, head]).isSome
#guard (prepare [head, ⟨root, owlVersionIRI, .literal (Literal.string "urn:v")⟩]).isNone
#guard (prepare [head, ⟨root, owlVersionIRI, .iri a⟩, ⟨root, owlVersionIRI, .iri b⟩]).isNone
#guard (prepare [head, ⟨root, owlImports, .bnode "remote"⟩]).isNone

-- Table 4 excludes b because of the old property type. Table 5
-- removes its ontology typing and the redundant rdf:Property.
-- Table 6 changes oldAP to ap. Table 10 then consumes link.
private def old : List Triple := [head, link, other, redundant, oldAP]
private def stages (r : Preparation) : Bool :=
  r.header.node == root && r.header.rest.contains other && r.header.rest.contains oldAP &&
  r.header.rest.contains redundant && !r.header.rest.contains head &&
  !r.original.contains other && !r.original.contains redundant && !r.original.contains oldAP &&
  r.original.contains ap && r.original.contains link && !r.result.rest.contains link &&
  r.result.rest.contains ap && (r.result.onNode root).length == 1

#guard (prepare old).any stages
#guard (prepare (old.reverse ++ old)).any stages
#guard (prepare [head, link, other, ap]).isNone

-- The scope of declaration lookup includes imported and built-in names.
-- A triple using an unknown property is left for later stages.
#guard (prepare [head, link]).any fun r => r.result.rest == [link] && r.result.entries.isEmpty
#guard (prepare [head, importsB, link] [(.annotationProperty, p)]).any fun r =>
  r.header.imports.contains b && r.original == [link] &&
  r.result.rest.isEmpty && (r.result.onNode root).length == 1
#guard (prepare [head, importsB, link] [(.objectProperty, p)]).any fun r =>
  r.result.rest == [link] && r.result.entries.isEmpty

-- Punning with individual names is permitted. Other conflicts
-- arise only after replacement, declaration extraction or import.
private def cls : Triple := typeTriple (.iri p) owlClass
private def prop : Triple := typeTriple (.iri p) owlObjectProperty
private def reified : List Triple := frameList owlAxiom "decl" ap
#guard (prepare [head, cls, typeTriple (.iri p) owlNamedIndividual]).isSome
#guard (prepare [head, cls, typeTriple (.iri p) rdfsDatatype]).isNone
#guard (prepare [head, oldAP, prop]).isNone
#guard (prepare [head, oldAP, typeTriple (.iri p) owlTransitiveProperty]).isNone
#guard (prepare [head, typeTriple (.iri rdfsComment) owlObjectProperty]).isNone
#guard (prepare [head, importsB, cls] [(.datatype, p)]).isNone
#guard (prepare [head, importsB] [(.dataProperty, p), (.objectProperty, p)]).isNone
#guard (prepare (head :: prop :: reified)).isNone
#guard (prepare (head :: link :: reified)).any fun r =>
  !r.result.rest.contains link && isRIND r.original (.bnode "decl")

-- An annotation on an annotation is consumed first. Table 8 continues
-- to refer to the frame before Table 10 removed it.
private def label : Triple := ⟨root, rdfsLabel, .literal (Literal.string "ontology")⟩
private def child : Triple := ⟨.bnode "ann", rdfsComment, .iri b⟩
private def nested : List Triple := head :: label :: child :: frameList owlAnnotation "ann" label
private def collected (r : Preparation) : Bool :=
  r.result.rest.isEmpty && isRIND r.original (.bnode "ann") &&
  !isRIND r.result.rest (.bnode "ann") &&
  match r.result.onNode r.header.node with
  | [.mk [.mk [] prop (.iri obj)] outer (.lit l)] =>
    prop == rdfsComment && obj == b && outer == rdfsLabel && l == Literal.string "ontology"
  | _ => false

#guard (prepare nested).any collected
#guard (prepare nested.reverse).any collected

theorem duplicates (xs : List Triple) (imp : List (EntityKind × WfIri)) :
    (∃ r, prepare (xs ++ xs) (imp ++ imp) = some r) ↔ ∃ r, prepare xs imp = some r := by
  apply prepare_success_congr
  · rw [GraphDen.ofList_append, GraphDen.union_self]
  · funext k i
    simp [ofDeclarations]

theorem stage_subset {xs : List Triple} {imp : List (EntityKind × WfIri)} {r : Preparation}
    (ok : prepare xs imp = some r) :
    GraphDen.ofList r.result.rest ⊆ GraphDen.ofList r.original := by
  obtain ⟨original, prep⟩ := prepare_sound ok
  rw [original]
  exact prep.subset

#print axioms duplicates
#print axioms stage_subset

end L4Factoidal.OWL.Mapping.PreparationTests
