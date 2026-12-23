/-
OWL 2 Structural Specification §3.6 and Mapping to RDF Graphs §§3.1–3.2
(2012). Two triples, an anonymous ontology header and a named edge,
are considered as a set. There is no restriction on the other graphs
in the retrieval environment. A declaration used while reading the
edge must have a source in this document's own imports closure.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
-/
import L4Factoidal.OWL.MappingAssignmentFailure
import L4Factoidal.OWL.MappingTaskDomain

namespace L4Factoidal.OWL.Mapping.BareAssertion
open L4Factoidal.RDF Struct Profiles.Identification

def graph (header : BNodeId) (x p y : WfIri) : GraphDen :=
  {typeTriple (.bnode header) owlOntology} ∪ {⟨.iri x,p,.iri y⟩}

/-- Exclude the structural rows and implicit property declarations
which could otherwise give meaning to this predicate. -/
def Ordinary (p : WfIri) : Prop :=
  p ∉ AssignmentFailure.other ∧ p ≠ owlEquivalentClass ∧ p ≠ rdfsRange ∧
  ¬ DL.Builtin .annotationProperty p ∧ ¬ DL.Builtin .objectProperty p ∧
  ¬ DL.Builtin .dataProperty p

instance (p : WfIri) : Decidable (Ordinary p) := by
  unfold Ordinary
  infer_instance

variable {header : BNodeId} {x p y : WfIri} {imp : Declarations}
    {o : StructuralOntology} {Id V : Type} {d : RdfInput Id} {D : DS.DatatypeMap V}

/-- Exclusion.
Says: A nonstructural predicate cannot be the type predicate.
Does not say: All reserved vocabulary is excluded. -/
private theorem nonType (ok : Ordinary p) : p ≠ rdfType :=
  fun e => ok.1 (e.symm ▸ List.mem_cons_self)

/-- Exclusion.
Says: Neither triple provides an IRI import edge.
Does not say: The retrieval function is empty. -/
theorem no_imports (ok : Ordinary p) :
    ∀ s i, (⟨s,owlImports,.iri i⟩ : Triple) ∉ graph header x p y := by
  have ne : p ≠ owlImports := fun e => ok.1 (e.symm ▸ (by decide : owlImports ∈ AssignmentFailure.other))
  intro s i
  simp [graph,typeTriple,ne.symm,show owlImports ≠ rdfType by decide]

/-- Invariance.
Says: Neither triple triggers an addition or replacement in Table 6.
Does not say: A different typing triple would be inert. -/
private theorem unchanged (ok : Ordinary p) :
    table6 (graph header x p y) ⊆ graph header x p y := by
  rintro _ ⟨t,mem,rule⟩
  have named : ¬ NamedType t := by
    rcases mem with rfl | rfl
    · exact fun h => h.1
    · exact fun h => nonType ok h.2
  rcases rule with ⟨_,rfl⟩ | ⟨op,_⟩ | ⟨oc,_⟩
  · exact mem
  · exact (named op.1).elim
  · exact (named oc.1).elim

/-- Exclusion.
Says: Neither an ordinary nor a reified declaration can be read,
even when Table 6 is applied before the header is removed.
Does not say: The predicate lacks a declaration in another graph. -/
private theorem absent (ok : Ordinary p) (k : EntityKind) :
    ¬ Decl (table6 (graph header x p y)) k p := by
  rintro (direct | ⟨b,frame⟩)
  · have mem := unchanged ok direct
    simp [graph,typeTriple,(nonType ok).symm] at mem
  · have mem := unchanged ok ((reifiedDeclaration_iff _ _ _ _).mp frame).1
    simp [graph,typeTriple,show owlAxiom ≠ owlOntology by decide] at mem

/-- Necessity.
Says: Any successful parse with a supplied declaration environment
requires a property declaration for the predicate in that environment.
Does not say: Every property kind can consume a named edge. -/
theorem requires_property (r : FirstReading) (ok : Ordinary p)
    (parsed : r.Parses (graph header x p y) imp o) :
    imp .annotationProperty p ∨ imp .objectProperty p ∨ imp .dataProperty p := by
  have base : Parses (graph header x p y) imp o := by
    cases r with
    | iriOrBlank => exact FirstReading.parses_iriOrBlank.mp parsed
    | anyObject =>
      have noList : FirstReading.NoListType (graph header x p y) := by
        intro s
        simp [graph,typeTriple,(nonType ok).symm,show rdfList ≠ owlOntology by decide]
      exact (FirstReading.parses_same (fun h _ => FirstReading.same_of_clean noList.fixed h)).mp parsed
  obtain ⟨der,_⟩ := base
  have row := AssignmentFailure.necessary der (i := x) (p := p) (o := .iri y) (.inr rfl)
  have localDecl := absent (header := header) (x := x) (y := y) ok
  obtain ⟨special,equiv,range,ann,obj,data⟩ := ok
  simp only [AssignmentFailure.Possible,special,AllDecl,localDecl,
    ann,obj,data,equiv,range,false_and,false_or,or_false] at row
  exact row

/-- Obstruction.
Says: No CP 1–5 population is available for either interpretation
of Table 5, even if other documents declare the predicate.
Does not say: The graph fails RDF/XML syntax or RDF-Based Semantics. -/
theorem blocked (r : FirstReading) (ok : Ordinary p)
    (read : d.fetch d.start = some (graph header x p y)) : r.Blocked d := by
  rintro ⟨_,F,root,doc,res,pop⟩
  have resolve := pop.1.entry
  rw [res] at resolve
  have parsed := (FirstReading.reads_no_imports r (o := doc root) read resolve
    (no_imports ok)).mp ⟨F,root,doc,res,pop,rfl⟩
  rw [FirstReading.no_imports r (no_imports ok)] at parsed
  have required := requires_property r ok parsed
  simp at required

/-- Exclusion.
Says: There is no Direct DL input on this reading for any vocabulary.
Does not say: There is no model of the edge as a logical assertion. -/
theorem no_input (r : FirstReading) (ok : Ordinary p)
    (read : d.fetch d.start = some (graph header x p y))
    (v : DS.Vocabulary D) (O : DS.Ontology) : ¬ r.DLInput d v O := by
  intro input
  exact (show Conformance.Language.dl ≠ .full by decide)
    (((blocked r ok read).language_iff D .dl).mp input.dl).2

/-- Consequence.
Says: This conclusion obstructs the positive entailment task
independently of the premises supplied in the catalogue.
Does not say: A consistency task on the premise is obstructed. -/
theorem positive_blocked {I : Purpose → Type} {docs : ∀ role, RdfInput (I role)}
    (r : FirstReading) (ok : Ordinary p)
    (read : (docs .conclusion).fetch (docs .conclusion).start = some (graph header x p y)) :
    r.TaskBlocked .positive docs :=
  ⟨.conclusion,.inr rfl,blocked r ok read⟩

#print axioms nonType
#print axioms no_imports
#print axioms unchanged
#print axioms absent
#print axioms requires_property
#print axioms blocked
#print axioms no_input
#print axioms positive_blocked
end L4Factoidal.OWL.Mapping.BareAssertion
