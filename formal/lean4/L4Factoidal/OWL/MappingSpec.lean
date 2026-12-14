/-
OWL 2 Mapping to RDF Graphs, second edition, §3.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

A relation from one parsed RDF graph to a structural ontology. Names
in each result use the blank-node scope of the graph after includes.
The caller supplies the augmented retrieval results and declarations
from directly and indirectly imported documents (Structural §3.6).
Structural well-formedness, DL restrictions, profile recognition and
the choice of semantics are independent obligations.
-/
import L4Factoidal.OWL.MappingIncludes
import L4Factoidal.OWL.MappingPreparation
import L4Factoidal.OWL.MappingAxioms
import L4Factoidal.RDF.Spec11

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct Struct.Structural

abbrev StructuralOntology := OntologyDen AxiomId AnnotationId

/-- Only the RDF term forms common to OWL 2 and this carrier.
The literal representation uses the repository's RDF 1.1 convention. -/
def Input (g : GraphDen) : Prop := ∀ t ∈ g, Spec11.Term11 t.o

def ontology (h : Header) (s : ANN.State) (original : GraphDen)
    (ordinary legacy : Axioms.Result) : StructuralOntology where
  iri := h.iri
  versionIri := h.version
  imports := h.imports
  annotations := ANN.OntologyAnnotations s h.node
  axioms x := ordinary x ∨ ANN.Assertion original s x ∨ legacy x

/-- Witnesses for the stages after §3.1.1. In particular the blank nodes
in RIND are recorded before Table 10 deletes any reification triples.
The last residual is required to be empty by LegacyRun.done. -/
structure Derivation (g : GraphDen) (imported : Declarations) where
  header : Header
  collected : ANN.State
  maps : Assignments
  afterExpressions : GraphDen
  afterAxioms : GraphDen
  ordinary : Axioms.Result
  legacy : Axioms.Result
  input : Input g
  prepared : Prepared g imported header collected
  lists : SeparateLists collected.graph
  expressions : Expressions.Run
    (initial (AllDecl (declarationResidual (header.residual g)) imported)) collected.graph
    maps afterExpressions
  axioms : Axioms.Run maps collected.ann afterExpressions ordinary afterAxioms
  compatibility : Axioms.LegacyRun maps afterAxioms legacy

variable {g : GraphDen} {imported : Declarations}

def Derivation.result (d : Derivation g imported) : StructuralOntology :=
  ontology d.header d.collected (declarationResidual (d.header.residual g)) d.ordinary d.legacy

/-- The intermediate graph has already undergone include processing. -/
def Parses (g : GraphDen) (imported : Declarations) (o : StructuralOntology) : Prop :=
  ∃ d : Derivation g imported, d.result = o

/-- CP 2.2 and CP 3.3 on a document, given the external inputs above.
Retrieval failure leaves a real import to be resolved by the enclosing
canonical parsing process. It is never an empty imported ontology. -/
def Maps (fetch : WfIri → Option GraphDen) (g : GraphDen) (imported : Declarations)
    (o : StructuralOntology) : Prop :=
  Input g ∧ ∃ h, Includes fetch g h ∧ Parses h imported o

variable {o p : StructuralOntology} {fetch : WfIri → Option GraphDen}

theorem Parses.validHeader (h : Parses g imported o) : o.validHeader := by
  obtain ⟨d,rfl⟩ := h
  intro someVersion
  exact Option.ne_none_iff_exists'.mp (d.prepared.unique.1.valid_version
    (Option.ne_none_iff_exists'.mpr someVersion))

theorem Parses.fixedHeader (a : Parses g imported o) (b : Parses g imported p) :
    o.iri = p.iri ∧ o.versionIri = p.versionIri ∧ o.imports = p.imports := by
  obtain ⟨d,rfl⟩ := a
  obtain ⟨e,rfl⟩ := b
  have eq := d.prepared.same_header e.prepared
  exact ⟨congrArg Header.iri eq, congrArg Header.version eq, congrArg Header.imports eq⟩

theorem Maps.no_imports (none : ∀ x i, (⟨x, owlImports, .iri i⟩ : Triple) ∉ g) :
    Maps fetch g imported o ↔ Parses g imported o := by
  simp only [Maps, Includes.no_imports none, exists_eq_left]
  exact and_iff_right_of_imp fun ⟨d,_⟩ => d.input

theorem Maps.validHeader (ok : Maps fetch g imported o) : o.validHeader := by
  obtain ⟨_,_,_,parse⟩ := ok
  exact parse.validHeader

/-- All triples left after parsing expressions are accounted for in
an axiom present in the result. This includes list and frame triples. -/
theorem Derivation.accounted (d : Derivation g imported) {t : Triple}
    (mem : t ∈ d.afterExpressions) :
    (∃ m : Axioms.Pattern, Axioms.Table16 d.maps m.row m.side ∧ t ∈ m.triples ∧
      d.result.axioms (m.result d.collected.ann)) ∨
    (∃ row side, Axioms.Legacy d.maps row side ∧ t ∈ ({row.main} ∪ side : GraphDen) ∧
      d.result.axioms (axiomId row.body)) := by
  by_cases rest : t ∈ d.afterAxioms
  · obtain ⟨row,side,rule,used,_,h⟩ := d.compatibility.accounted rest
    exact .inr ⟨row,side,rule,used,.inr (.inr h)⟩
  · obtain ⟨m,rule,used,_,h⟩ := d.axioms.accounted mem rest
    exact .inl ⟨m,rule,used,.inl h⟩

#print axioms Parses.validHeader
#print axioms Parses.fixedHeader
#print axioms Maps.no_imports
#print axioms Maps.validHeader
#print axioms Derivation.accounted

end L4Factoidal.OWL.Mapping
