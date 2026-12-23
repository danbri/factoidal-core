/-
OWL 2 Mapping to RDF Graphs (2012), §3, Tables 3 and 5–7.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
OWL 2 Structural Specification (2012), §3.6, CP 1–5.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

An IRI at the end of a Table 3 sequence must be rdf:nil. The test is
syntactic, irrespective of how an RDF interpretation maps the IRIs.
There are two distinct questions. Can the requested head supply a
sequence? Can the mapping consume every triple, even if there is an
alternative sequence or the head is never requested?
-/
import L4Factoidal.OWL.MappingListFailure
import L4Factoidal.OWL.MappingTaskDomain

namespace L4Factoidal.OWL.Mapping.OpenList
open L4Factoidal.RDF Struct

variable {g : GraphDen} {x y : BNodeId} {bad : WfIri} {Id : Type} {d : RdfInput Id}

/-- Exclusion.
Says: A cell whose only possible continuation is a non-nil IRI cannot
start a Table 3 sequence in any subgraph.
Does not say: A continuation actually occurs. -/
theorem tail_no_sequence
    (lastTail : ∀ t, (⟨.bnode y,rdfRest,t⟩ : Triple) ∈ g → t = .iri bad)
    (wrong : bad ≠ rdfNil) : ListFailure.NoSequence g (.bnode y) := by
  apply (ListFailure.cell_iff y).mpr
  intro _ t _ rest
  rw [lastTail t rest]
  exact (ListFailure.iri_iff bad).mpr wrong

/-- Exclusion.
Says: If all continuations from the head lead to the same such cell,
no subgraph supplies a sequence from the head either.
Does not say: One bad path rules out all alternatives. -/
theorem no_sequence
    (firstTail : ∀ t, (⟨.bnode x,rdfRest,t⟩ : Triple) ∈ g → t = .bnode y)
    (lastTail : ∀ t, (⟨.bnode y,rdfRest,t⟩ : Triple) ∈ g → t = .iri bad)
    (wrong : bad ≠ rdfNil) : ListFailure.NoSequence g (.bnode x) := by
  apply (ListFailure.cell_iff x).mpr
  intro _ t _ rest
  rw [firstTail t rest]
  exact tail_no_sequence lastTail wrong

/-- Characterisation.
Says: Given both first edges and exactly the indicated rest edges, a
Table 3 pattern exists at the head exactly when the final IRI is rdf:nil.
Does not say: The members satisfy the sorts of a particular OWL row. -/
theorem pattern_iff_nil {a b : Term}
    (first : (⟨.bnode x,rdfFirst,a⟩ : Triple) ∈ g)
    (rest : (⟨.bnode x,rdfRest,.bnode y⟩ : Triple) ∈ g)
    (second : (⟨.bnode y,rdfFirst,b⟩ : Triple) ∈ g)
    (tail : (⟨.bnode y,rdfRest,.iri bad⟩ : Triple) ∈ g)
    (firstTail : ∀ t, (⟨.bnode x,rdfRest,t⟩ : Triple) ∈ g → t = .bnode y)
    (lastTail : ∀ t, (⟨.bnode y,rdfRest,t⟩ : Triple) ∈ g → t = .iri bad) :
    (∃ c, ListPattern g (.bnode x) c) ↔ bad = rdfNil := by
  constructor
  · intro found
    apply Classical.byContradiction
    intro wrong
    exact ListFailure.noSequence_iff.mp (no_sequence firstTail lastTail wrong) found
  · rintro rfl
    exact ListFailure.prepend first rest (ListFailure.prepend second tail ⟨_,.nil⟩)

/-- Exclusion.
Says: Table 6 preserves subjects and cannot introduce owl:Axiom types
on blank nodes. Under these absences Table 7 cannot declare rdf:rest.
Does not say: Imported or built-in declarations have been checked. -/
private theorem absent
    (noSubject : ∀ p t, (⟨.iri rdfRest,p,t⟩ : Triple) ∉ g)
    (noReification : ∀ b, typeTriple (.bnode b) owlAxiom ∉ g)
    (k : EntityKind) : ¬ Decl (table6 g) k rdfRest := by
  rintro (⟨⟨s,p,t⟩,mem,rule⟩ | ⟨b,frame⟩)
  · have subj : Subject.iri rdfRest = s := by
      rcases rule with ⟨_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩ <;> exact congrArg Triple.s eq
    subst s
    exact noSubject p t mem
  · obtain ⟨t,mem,rule⟩ := ((reifiedDeclaration_iff _ _ _ _).mp frame).1
    rcases rule with ⟨_,rfl⟩ | ⟨op,eq⟩ | ⟨oc,eq⟩
    · exact noReification b mem
    · have subj : Subject.bnode b = t.s := congrArg Triple.s eq
      have named := op.1.1
      rw [← subj] at named
      exact named
    · have subj : Subject.bnode b = t.s := congrArg Triple.s eq
      have named := oc.1.1
      rw [← subj] at named
      exact named

/-- Necessity.
Says: In the absence of local declarations for rdf:rest and explicit
list types, consuming the bad edge on either Table 5 reading requires
an imported annotation or object property declaration for rdf:rest.
Does not say: Such a declaration suffices or is legal in OWL 2 DL. -/
theorem requires_property {imp : Declarations} {o : StructuralOntology}
    (r : FirstReading)
    (tail : (⟨.bnode y,rdfRest,.iri bad⟩ : Triple) ∈ g) (wrong : bad ≠ rdfNil)
    (noList : FirstReading.NoListType g)
    (noSubject : ∀ p t, (⟨.iri rdfRest,p,t⟩ : Triple) ∉ g)
    (noReification : ∀ b, typeTriple (.bnode b) owlAxiom ∉ g)
    (parsed : r.Parses g imp o) :
    imp .annotationProperty rdfRest ∨ imp .objectProperty rdfRest := by
  have base : Parses g imp o := by
    cases r with
    | iriOrBlank => exact FirstReading.parses_iriOrBlank.mp parsed
    | anyObject =>
      exact (FirstReading.parses_same (fun h _ => FirstReading.same_of_clean noList.fixed h)).mp parsed
  apply Classical.byContradiction
  intro none
  have failure : ListTypeFailure.Failure g imp := by
    refine ⟨y,rdfRest,bad,tail,.inr ⟨rfl,wrong⟩,?_,?_,
      fun h => ((by decide : rdfRest ≠ rdfType) h).elim⟩
    · rintro (localDecl | imported | builtin)
      · exact absent noSubject noReification _ localDecl
      · exact none (.inr imported)
      · exact (by decide : ¬ DL.Builtin .objectProperty rdfRest) builtin
    · rintro (localDecl | imported | builtin)
      · exact absent noSubject noReification _ localDecl
      · exact none (.inl imported)
      · exact (by decide : ¬ DL.Builtin .annotationProperty rdfRest) builtin
  exact failure.no_parses base

/-- Obstruction.
Says: With no import or local source of the required declarations and
no explicit list types, the bad edge blocks CP 1–5 on either reading.
Does not say: The RDF graph is inconsistent or fails RDF/XML syntax. -/
theorem blocked (r : FirstReading) (read : d.fetch d.start = some g)
    (tail : (⟨.bnode y,rdfRest,.iri bad⟩ : Triple) ∈ g) (wrong : bad ≠ rdfNil)
    (noImports : ∀ s i, (⟨s,owlImports,.iri i⟩ : Triple) ∉ g)
    (noList : FirstReading.NoListType g)
    (noSubject : ∀ p t, (⟨.iri rdfRest,p,t⟩ : Triple) ∉ g)
    (noReification : ∀ b, typeTriple (.bnode b) owlAxiom ∉ g) : r.Blocked d := by
  rintro ⟨_,F,root,doc,res,pop⟩
  have resolve := pop.1.entry
  rw [res] at resolve
  have parsed := (FirstReading.reads_no_imports r (o := doc root) read resolve noImports).mp
    ⟨F,root,doc,res,pop,rfl⟩
  rw [FirstReading.no_imports r noImports] at parsed
  exact (requires_property r tail wrong noList noSubject noReification parsed).elim id id

#print axioms tail_no_sequence
#print axioms no_sequence
#print axioms pattern_iff_nil
#print axioms absent
#print axioms requires_property
#print axioms blocked
end L4Factoidal.OWL.Mapping.OpenList
