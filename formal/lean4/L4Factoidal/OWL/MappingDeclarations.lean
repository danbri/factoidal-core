/-
OWL 2 Mapping to RDF Graphs, second edition, §§3.1.2 and 3.2.1.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

The input to Table 5 is the graph remaining after header removal.
Table 7 reads the result of Table 6 without removing any triples.
Table 9 uses AllDecl, including built-in and imported declarations.
-/
import L4Factoidal.OWL.MappingReification
import L4Factoidal.OWL.EntityVocabulary

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct

def typeTriple (s : Subject) (kind : WfIri) : Triple := ⟨s, rdfType, .iri kind⟩

/-- Read the bare variables y and z of Table 5 like x in §1, as IRIs
or blank nodes. MappingListReadings compares the alternative for y. -/
def NodeEdge (g : GraphDen) (s : Subject) (p : WfIri) : Prop :=
  ∃ t ∈ g, t.s = s ∧ t.p = p ∧ t.o.toSubject?.isSome

/-- Table 5 tests all left-hand patterns against the same graph.
SymmetricProperty is absent from this table even though it appears in Table 6. -/
def Redundant (g : GraphDen) (t : Triple) : Prop :=
  t.p = rdfType ∧
    (t.o = .iri owlOntology ∨
    (t.o = .iri rdfsClass ∧
      ∃ c ∈ [owlClass, rdfsDatatype, owlDataRange, owlRestriction], typeTriple t.s c ∈ g) ∨
    (t.o = .iri owlClass ∧ typeTriple t.s owlRestriction ∈ g) ∨
    (t.o = .iri rdfProperty ∧
      ∃ c ∈ [owlObjectProperty, owlFunctionalProperty, owlInverseFunctionalProperty,
          owlTransitiveProperty, owlDatatypeProperty, owlAnnotationProperty, owlOntologyProperty],
        typeTriple t.s c ∈ g) ∨
    (t.o = .iri rdfList ∧ NodeEdge g t.s rdfFirst ∧ NodeEdge g t.s rdfRest))

def table5 (g : GraphDen) : GraphDen := ⟨fun t => t ∈ g ∧ ¬ Redundant g t⟩

/-- Table 6 only matches named subjects. -/
def NamedType (t : Triple) : Prop :=
  (match t.s with | .iri _ => True | .bnode _ => False) ∧ t.p = rdfType

def OntologyProperty (t : Triple) : Prop := NamedType t ∧ t.o = .iri owlOntologyProperty

def ObjectCharacteristic (t : Triple) : Prop :=
  NamedType t ∧ t.o ∈ [.iri owlInverseFunctionalProperty, .iri owlTransitiveProperty,
    .iri owlSymmetricProperty]

/-- The first row replaces its source. Each remaining row retains
its source and contributes an object property declaration. -/
def Replacement (t u : Triple) : Prop :=
  (¬ OntologyProperty t ∧ u = t) ∨
  (OntologyProperty t ∧ u = typeTriple t.s owlAnnotationProperty) ∨
  (ObjectCharacteristic t ∧ u = typeTriple t.s owlObjectProperty)

def table6 (g : GraphDen) : GraphDen := ⟨fun u => ∃ t ∈ g, Replacement t u⟩

private theorem Replacement.stable {t u : Triple} (h : Replacement t u) :
    ¬ OntologyProperty u ∧ (u = t ∨ ¬ ObjectCharacteristic u) := by
  rcases h with ⟨hn, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨hn, .inl rfl⟩
  all_goals
    refine ⟨fun op => ?_, .inr (fun oc => ?_)⟩
    · exact absurd op.2 (by change Term.iri _ ≠ Term.iri _; decide)
    · exact absurd oc.2 (by change Term.iri _ ∉ _; decide)

/-- The stipulated fixed point is reached in one parallel application.
No new triple triggers a further change. -/
theorem table6_idempotent (g : GraphDen) : table6 (table6 g) = table6 g := by
  apply GraphDen.ext
  intro v
  constructor
  · rintro ⟨u, ⟨t, ht, hu⟩, hv⟩
    obtain ⟨hn, eq | nc⟩ := hu.stable
    · subst u; exact ⟨t, ht, hv⟩
    · rcases hv with ⟨_, rfl⟩ | ⟨op, _⟩ | ⟨oc, _⟩
      · exact ⟨t, ht, hu⟩
      · exact (hn op).elim
      · exact (nc oc).elim
  · rintro ⟨t, ht, hv⟩
    exact ⟨v, ⟨t, ht, hv⟩, .inl ⟨hv.stable.1, rfl⟩⟩

def declarationResidual (g : GraphDen) : GraphDen := table6 (table5 g)

/-! ## Table 7 -/

abbrev Declarations := EntityKind → WfIri → Prop

def declarationType : EntityKind → WfIri
  | .cls => owlClass
  | .datatype => rdfsDatatype
  | .objectProperty => owlObjectProperty
  | .dataProperty => owlDatatypeProperty
  | .annotationProperty => owlAnnotationProperty
  | .namedIndividual => owlNamedIndividual

def ReifiedDeclaration (g : GraphDen) (k : EntityKind) (i : WfIri) (b : BNodeId) : Prop :=
  Reifies g owlAxiom b (typeTriple (.iri i) (declarationType k))

theorem reifiedDeclaration_iff (g : GraphDen) (k : EntityKind) (i : WfIri) (b : BNodeId) :
    ReifiedDeclaration g k i b ↔
      typeTriple (.bnode b) owlAxiom ∈ g ∧
      (⟨.bnode b, owlAnnotatedSource, .iri i⟩ : Triple) ∈ g ∧
      (⟨.bnode b, owlAnnotatedProperty, .iri rdfType⟩ : Triple) ∈ g ∧
      (⟨.bnode b, owlAnnotatedTarget, .iri (declarationType k)⟩ : Triple) ∈ g :=
  reifies_iff g owlAxiom b (typeTriple (.iri i) (declarationType k))

/-- Each of the six kinds has two rows. The reified pattern does
not require that the ordinary type triple also occur. -/
def Decl (g : GraphDen) : Declarations := fun k i =>
  typeTriple (.iri i) (declarationType k) ∈ g ∨ ∃ b, ReifiedDeclaration g k i b

/-- Structural Specification §3.6, CP 3.1. The caller supplies the union
of declarations of *all* directly and indirectly imported documents.
The implicit declarations are those of Structural Specification Table 5. -/
def AllDecl (g : GraphDen) (imported : Declarations) : Declarations :=
  fun k i => Decl g k i ∨ imported k i ∨ DL.Builtin k i

/-! ## Table 9 -/

/-- The inequalities concern definedness, independent of values.
No restriction is imposed here on punning with a named individual. -/
def Exclusive (ce dr ope dpe ap : Prop) : Prop :=
  ¬ (ope ∧ dpe) ∧ ¬ (ope ∧ ap) ∧ ¬ (dpe ∧ ap) ∧ ¬ (ce ∧ dr)

def Compatible (d : Declarations) : Prop :=
  ∀ i, Exclusive (d .cls i) (d .datatype i) (d .objectProperty i)
    (d .dataProperty i) (d .annotationProperty i)

structure Assignments where
  CE : Subject → Option ClassExpr
  DR : Subject → Option DataRange
  OPE : Subject → Option ObjPropExpr
  DPE : Subject → Option WfIri
  AP : Subject → Option WfIri

def Assignments.valid (a : Assignments) : Prop :=
  ∀ x, Exclusive (a.CE x).isSome (a.DR x).isSome (a.OPE x).isSome
    (a.DPE x).isSome (a.AP x).isSome

/-- Later steps may fill undefined slots but must preserve all assignments. -/
def Assignments.extendsMap (later earlier : Assignments) : Prop :=
  (∀ x y, earlier.CE x = some y → later.CE x = some y) ∧
  (∀ x y, earlier.DR x = some y → later.DR x = some y) ∧
  (∀ x y, earlier.OPE x = some y → later.OPE x = some y) ∧
  (∀ x y, earlier.DPE x = some y → later.DPE x = some y) ∧
  (∀ x y, earlier.AP x = some y → later.AP x = some y)

theorem Assignments.extendsMap.trans {a b c : Assignments}
    (cb : c.extendsMap b) (ba : b.extendsMap a) : c.extendsMap a := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := cb
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := ba
  exact ⟨fun x y => c₁ x y ∘ b₁ x y, fun x y => c₂ x y ∘ b₂ x y,
    fun x y => c₃ x y ∘ b₃ x y, fun x y => c₄ x y ∘ b₄ x y, fun x y => c₅ x y ∘ b₅ x y⟩

def assignEntities (f : EntityKind → Subject → Option WfIri) : Assignments where
  CE x := (f .cls x).map ClassExpr.cls
  DR x := (f .datatype x).map DataRange.datatype
  OPE x := (f .objectProperty x).map ObjPropExpr.prop
  DPE := f .dataProperty
  AP := f .annotationProperty

open Classical in
noncomputable def initialEntity (d : Declarations) (k : EntityKind) : Subject → Option WfIri
  | .iri i => if d k i then some i else none
  | .bnode _ => none

/-- Table 9 initializes the five functions from AllDecl(G). -/
noncomputable def initial (d : Declarations) : Assignments := assignEntities (initialEntity d)

private theorem initial_defined (d : Declarations) (k : EntityKind) (i : WfIri) :
    (initialEntity d k (.iri i)).isSome ↔ d k i := by
  by_cases h : d k i <;> simp [initialEntity, h]

theorem initial_valid_iff (d : Declarations) : (initial d).valid ↔ Compatible d := by
  simp only [initial, assignEntities, Assignments.valid, Compatible, Exclusive, Option.isSome_map]
  constructor
  · intro h i; simpa only [initial_defined] using h (.iri i)
  · intro h x
    cases x with
    | iri i => simpa only [initial_defined] using h i
    | bnode b => simp [initialEntity]

#print axioms table6_idempotent
#print axioms initial_valid_iff

end L4Factoidal.OWL.Mapping
