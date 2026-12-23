/-
OWL 2 Mapping to RDF Graphs (2012), §§3.1.2–3.2.6, Tables 4–18.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

For an rdf:type triple between two IRIs, the position of the object
can force a class assignment. No assumption about the shape of the
other triples is needed. Lists and compound axioms may share these
IRIs as objects, but their auxiliary triples have blank subjects.
-/
import L4Factoidal.OWL.MappingAssignmentFailure

namespace L4Factoidal.OWL.Mapping.ClassFailure
open L4Factoidal.RDF Struct Axioms AssignmentFailure

/-- Allow the type objects used by headers, deletion or replacement
patterns, declarations, property characteristics and OWL 1 markers. -/
def markers : List WfIri :=
  [owlOntology,rdfsClass,owlClass,rdfProperty,rdfList,owlOntologyProperty,
   rdfsDatatype,owlObjectProperty,owlDatatypeProperty,owlAnnotationProperty,
   owlNamedIndividual,owlFunctionalProperty,owlInverseFunctionalProperty,
   owlReflexiveProperty,owlIrreflexiveProperty,owlSymmetricProperty,
   owlAsymmetricProperty,owlTransitiveProperty,owlDeprecatedClass,owlDeprecatedProperty]

/-- Even rdf:type can have a property assignment before the structural
restrictions on reserved IRIs are checked. A data property assertion
would require a literal in the object position. -/
def Possible (d : Declarations) (c : WfIri) : Prop :=
  c ∈ markers ∨ d .cls c ∨ d .objectProperty rdfType ∨ d .annotationProperty rdfType

variable {g u : GraphDen} {a : Assignments} {d : Declarations} {i c : WfIri}

private theorem kept (h : Header) (mem : typeTriple (.iri i) c ∈ g) (plain : c ∉ markers) :
    typeTriple (.iri i) c ∈ declarationResidual (h.residual g) := by
  have marker (k : WfIri) (eq : Term.iri c = .iri k) (known : k ∈ markers) : False :=
    plain ((Term.iri.inj eq).symm ▸ known)
  refine ⟨typeTriple (.iri i) c,⟨⟨mem,?_⟩,?_⟩,.inl ⟨?_,rfl⟩⟩
  · rintro ⟨_,⟨_,eq⟩ | ⟨imp,_⟩ | ⟨ver,_⟩⟩
    · exact marker _ eq (by simp [markers])
    · exact (by decide : rdfType ≠ owlImports) imp
    · exact (by decide : rdfType ≠ owlVersionIRI) ver
  · rintro ⟨_,eq | ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨eq,_⟩⟩ <;> exact marker _ eq (by simp [markers])
  · exact fun op => marker _ op.2 (by simp [markers])

private def Accounts (d : Declarations) (t : Triple) : Prop :=
  t.p ≠ rdfType ∨ ∀ k, t.o = .iri k → Possible d k

private theorem binary {r : Occurrence} (row : Binary a r) (bd : Bounds g d a) :
    Accounts d r.main := by
  cases row <;> dsimp only [Accounts,typeTriple] <;> try exact .inl (by decide)
  case declaration k _ =>
    right
    intro j eq
    rw [← Term.iri.inj eq]
    exact .inl (by cases k <;> simp [declarationType,markers])
  case characteristic ch _ _ _ =>
    right
    intro j eq
    rw [← Term.iri.inj eq]
    exact .inl (by cases ch <;> simp [characteristicType,markers])
  case functionalDataProperty =>
    right
    intro j eq
    rw [← Term.iri.inj eq]
    exact .inl (by simp [markers])
  case classAssertion x y z ce =>
    right
    intro j eq
    have h := bd.ce _ _ ce
    change y.toTerm = .iri j at eq
    rw [eq] at h
    exact .inr (.inl h)
  case objectPropertyAssertion x z y p op =>
    by_cases ty : y = rdfType
    · subst y
      exact .inr fun _ _ => .inr (.inr (.inl (bd.op _ _ op)))
    · exact .inl ty
  case dataPropertyAssertion => exact .inr fun _ eq => nomatch eq
  case annotationProperty ann =>
    cases ann <;> dsimp only <;> try exact .inl (by decide)
    all_goals
      right
      intro j eq
      rw [← Term.iri.inj eq]
      exact .inl (by simp [markers])

private theorem ordinary {m : Pattern} (row : Table16 a m.row m.side) (bd : Bounds g d a)
    (mem : typeTriple (.iri i) c ∈ m.triples) : Possible d c := by
  have main : typeTriple (.iri i) c = m.row.main := by
    rcases mem with main | side | extra
    · exact main
    · rcases row with ⟨_,empty⟩ | comp
      · rw [empty] at side; exact False.elim side
      · exact (auxCompound comp i _ _ side).elim
    · exact (auxExtra m i _ _ extra).elim
  rcases row with ⟨bin,_⟩ | comp
  · have ok := binary bin bd
    rw [← main] at ok
    exact ok.resolve_left (fun h => h rfl) c rfl
  · generalize m.side = u at comp
    generalize m.row = r at comp main
    cases comp <;> simp +decide only [typeTriple,Triple.mk.injEq,false_and,and_false] at main
    all_goals cases main.1

private theorem legacy {r : Occurrence} (row : Legacy a r u)
    (mem : typeTriple (.iri i) c ∈ ({r.main} ∪ u : GraphDen)) : False := by
  have main : typeTriple (.iri i) c = r.main := mem.resolve_right (auxLegacy row i _ _)
  have predicate : rdfType = r.main.p := congrArg Triple.p main
  cases row <;> dsimp only at predicate <;> exact absurd predicate (by decide)

theorem necessary (der : Derivation g d) (mem : typeTriple (.iri i) c ∈ g) :
    Possible (AllDecl (table6 g) d) c := by
  by_cases marker : c ∈ markers
  · exact .inl marker
  by_cases ap : AllDecl (table6 g) d .annotationProperty rdfType
  · exact .inr (.inr (.inr ap))
  have ann := survivesAnn der.prepared.run (p := rdfType)
    (fun h => ap (more der.header _ _ h)) (kept der.header mem marker)
  have expr := survivesExpr der.expressions ann
  by_cases last : typeTriple (.iri i) c ∈ der.afterAxioms
  · obtain ⟨_,_,row,used,_⟩ := der.compatibility.accounted last
    exact (legacy row used).elim
  obtain ⟨m,row,used,_⟩ := der.axioms.accounted expr last
  exact ordinary (m := m) row (upper der) used

def Failure (g : GraphDen) (d : Declarations) : Prop :=
  ∃ i c, typeTriple (.iri i) c ∈ g ∧ ¬ Possible (AllDecl (table6 g) d) c

theorem Failure.no_parses {ont : StructuralOntology} (bad : Failure g d) : ¬ Parses g d ont := by
  obtain ⟨_,_,mem,blocked⟩ := bad
  rintro ⟨der,_⟩
  exact blocked (necessary der mem)

#print axioms necessary
#print axioms Failure.no_parses
end L4Factoidal.OWL.Mapping.ClassFailure
