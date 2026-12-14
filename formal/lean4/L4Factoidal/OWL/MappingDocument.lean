/-
Diagnostic client for OWL 2 Mapping to RDF Graphs §3, Second Edition.
A candidate combines verified header, declaration and annotation
steps with the existing partial expression and logical axiom reader.
Success does not certify the final empty graph, the import closure,
structural restrictions, profile membership or a reasoning result.
-/
import L4Factoidal.OWL.MappingPrepareCheck
import L4Factoidal.OWL.MappingListRoots
import L4Factoidal.OWL.MappingFrameCheck
import L4Factoidal.OWL.MappingAnnotationAssertions
import L4Factoidal.OWL.MappingPropertyCheck
import L4Factoidal.OWL.StructureFromRdf
import L4Factoidal.OWL.MappingBodyCheck

namespace L4Factoidal.OWL.Mapping.Document
open L4Factoidal.RDF Struct Struct.Structural

/-- Reuse the logical reader only for proposed bodies. Keep their
original triple for Table 17. Do not emit imported declarations. -/
def bodies (p : Preparation) (imported : List (EntityKind × WfIri)) :
    Except String (List Axioms.Occurrence) := do
  let g := p.result.rest.eraseDups
  let context := imported.map fun (k,i) => typeTriple (.iri i) (declarationType k)
  let c := { FromRdf.Ctx.ofGraph (g ++ context) with requireDeclarations := true }
  let units := c.units g
  let assigned := allDecl p.original imported
  let ap := assigned .annotationProperty
  let mut rows := #[]
  for t in g do
    if ap t.p then throw "unconsumed annotation"
    if let some a := annotationPropertyAxiom ap t then
      rows := rows.push (Axioms.Occurrence.mk t a)
    else
      if t.p == rdfsSubPropertyOf && (c.isAnnProp t.s || c.isAnnProp (t.o.toSubject?.getD t.s)) then
        throw "unresolved annotation subproperty"
      if t.p == rdfType then
        if let .iri i := t.o then
          if FromRdf.unitTypes.contains i.val && i != owlAxiom && (Axioms.carrier t).isNone then
            throw "unsupported axiom carrier"
        if !BodyCheck.carrierShape c t then throw "unmatched axiom carrier arcs"
        if !BodyCheck.restrictionShape c t then throw "unmatched restriction marker"
      for a in ← c.tripleAxioms units t do
        if !BodyCheck.supported assigned a then
          throw s!"unsupported Table 16 body: {FromRdf.showTripleShort t}"
        rows := rows.push ⟨t, a⟩
  return rows.toList

/-- The header is retained, as are assertion copies required by the
literal non-RIND clause. The two sets have different structural roles. -/
def assemble (p : Preparation) (rs : List Axioms.Occurrence) : Ontology where
  iri := p.header.header.iri
  versionIri := p.header.version
  imports := p.header.imports.eraseDups
  annotations := p.result.onNode p.header.node
  axioms := Axioms.attach p.result rs ++ p.result.assertions p.original

theorem annotations_iff (p : Preparation) (rs : List Axioms.Occurrence) (a : AnnotationId) :
    images annotationId (assemble p rs).annotations a ↔
      ANN.OntologyAnnotations p.result.den p.header.node a := Iff.rfl

theorem axioms_iff (p : Preparation) (rs : List Axioms.Occurrence) (a : AxiomId) :
    images axiomId (assemble p rs).axioms a ↔
      Axioms.Output p.result.den (· ∈ rs) a ∨
      ANN.Assertion (.ofList p.original) p.result.den a := by
  rw [← Axioms.attach_iff, ← ANN.Rows.assertions_iff]
  simp only [images, image, members, assemble, List.mem_append, or_and_right, exists_or]

/-- Adding these annotations and their assertion copies preserves
Direct Semantics for a fixed interpretation and chosen axiom bodies. -/
theorem correspond (p : Preparation) (rs : List Axioms.Occurrence) :
    Correspond (fun a => ∃ r ∈ rs, a = r.body) (fun a => a ∈ (assemble p rs).axioms) := by
  simp only [assemble, List.mem_append]
  exact (Axioms.correspond_attach p.result rs).trans
    (p.result.correspond_assertions p.original _)

/-- A caller that has resolved §3.1.1 includes and computed the union
of imported declarations may supply both here. -/
def candidate (p : Preparation) (imported : List (EntityKind × WfIri)) :
    Except String Ontology := do
  if !ListCheck.checkGraph p.result.rest then throw "malformed or shared RDF list"
  let rs ← bodies p imported
  let eligible := (rs.map (·.main)).filter BodyCheck.eligible
  if !Axioms.checkFrames p.result.rest eligible then throw "unresolved reification"
  return assemble p rs

def afterHeader (g : List Triple) (prepared : Option Preparation) : Except String Ontology := do
  let some p := prepared | throw (if (checkedHeader g).isNone then
    "missing or ambiguous header" else "incompatible declarations")
  candidate p []

/-- Standalone RDF/XML diagnostics do not guess at missing documents.
Each rejection describes a limitation of this reader. -/
def read (g : List Triple) : Except String Ontology := do
  if g.any (fun t => t.p == owlImports) then throw "requires import or include resolution"
  afterHeader g (prepare g [])

#print axioms annotations_iff
#print axioms axioms_iff
#print axioms correspond

end L4Factoidal.OWL.Mapping.Document
