/- Controls for the OWL 2 typing constraints and declaration consistency. -/
import L4Factoidal.OWL.EntityTyping

namespace L4Factoidal.OWL.Struct.DL.EntityTypingTests
open Structural L4Factoidal.RDF

private def noAnn : Annotations := fun _ => False
private def pair (p q : WfIri) (a : AxiomId) : Prop :=
  a = .sameIndividual noAnn (fun x => x = .named p ∨ x = .named q)

/-- §5.8.1 allows named individuals without declarations. §5.8.2
detects their absence. Choose distinct names for the two operands. -/
theorem optional (p q : WfIri) : Typing (pair p q) ∧ ¬ ConsistentDeclarations (pair p q) := by
  have decl (k : EntityKind) (i : WfIri) : Declared (pair p q) k i ↔ Builtin k i := by
    simp [Declared, pair]
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · rintro k i required ⟨a, h, occurs⟩
      unfold pair at h
      subst a
      cases k <;> simp [Entity.inAxiom, Uses, Entity.inBody, Entity.annotationUse,
        Entity.annotationBody, Datatype.inAxiom, Datatype.inBody, Datatype.annotations,
        noAnn] at occurs required
    · intro k l i _ _ x y
      exact Builtin.disjoint ((decl ..).mp x) ((decl ..).mp y)
    · intro i x y
      cases Builtin.disjoint ((decl ..).mp x) ((decl ..).mp y)
  · intro h
    exact (decl .namedIndividual p).mp (h _ _ ⟨_, rfl, ⟨rfl, Or.inl rfl⟩⟩)

private def two (k l : EntityKind) (p : WfIri) (a : AxiomId) : Prop :=
  a = .declaration noAnn k p ∨ a = .declaration noAnn l p

private theorem coverage (k l : EntityKind) (p : WfIri) :
    ConsistentDeclarations (two k l p) := by
  have only {t u : EntityKind} {i : WfIri}
      (h : Entity.inAxiom (.declaration noAnn t p) u i) : u = t ∧ i = p := by
    cases u <;> simp [Entity.inAxiom, Uses, Entity.inBody, Entity.annotationUse,
      Entity.annotationBody, Datatype.inAxiom, Datatype.inBody, Datatype.annotations,
      noAnn, eq_comm] at h ⊢ <;> exact h
  rintro u i ⟨a, h, occ⟩
  rcases h with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := only occ
    exact .of_axiom (anns := noAnn) (.inl rfl)
  · obtain ⟨rfl, rfl⟩ := only occ
    exact .of_axiom (anns := noAnn) (.inr rfl)

/-- Class and named individual declarations can share an IRI.
Assume it is not already a built-in datatype. -/
theorem punning (p : WfIri) (fresh : ¬ Builtin .datatype p) :
    Typing (two .cls .namedIndividual p) ∧ ConsistentDeclarations (two .cls .namedIndividual p) := by
  have h := coverage .cls .namedIndividual p
  refine ⟨⟨fun k i _ => h k i, ?_, ?_⟩, h⟩
  · have prop {k : EntityKind} {i : WfIri} (hk : PropertyKind k)
        (d : Declared (two .cls .namedIndividual p) k i) : Builtin k i := by
      rcases d with d | ⟨_, d⟩
      · exact d
      · cases k <;> simp [two, PropertyKind] at hk d
    intro k l i hk hl x y
    exact Builtin.disjoint (prop hk x) (prop hl y)
  · intro i x y
    simp [Declared, two] at x y
    rcases x with x | rfl
    · cases Builtin.disjoint x y
    · exact fresh y

/-- Complete declaration coverage alone does not ensure DL typing. -/
theorem property_clash (p : WfIri) :
    ConsistentDeclarations (two .objectProperty .annotationProperty p) ∧
    ¬ Typing (two .objectProperty .annotationProperty p) := by
  refine ⟨coverage _ _ _, fun h => ?_⟩
  cases h.2.1 .objectProperty .annotationProperty p trivial trivial
    (.of_axiom (anns := noAnn) (.inl rfl)) (.of_axiom (anns := noAnn) (.inr rfl))

theorem class_datatype_clash (p : WfIri) : ¬ Typing (two .cls .datatype p) :=
  fun h => h.2.2 p (.of_axiom (anns := noAnn) (.inl rfl)) (.of_axiom (anns := noAnn) (.inr rfl))

theorem annotation_iris (p s v i : WfIri) :
    ¬ Occurs (fun a => a = .annotationAssertion noAnn p (.named s) (.iri v)) .namedIndividual i := by
  rintro ⟨_, rfl, h⟩
  exact h

/-- ObjectInverseOf introduces a use of the underlying object
property. A data restriction in its filler requires a data property. -/
theorem nested_clash {ax : AxiomId → Prop} {p a : WfIri}
    (h : ax (.classAssertion noAnn
      (classId (.someValuesFrom (.inverse p) (.dataMinCard 1 p none))) (.named a))) :
    ¬ Typing ax := by
  have obj : Occurs ax .objectProperty p := ⟨_, h, .inr (.here rfl)⟩
  have data : Occurs ax .dataProperty p :=
    ⟨_, h, .inl (.child (y := classId (.dataMinCard 1 p none))
      ⟨_, rfl, rfl⟩ (.here ⟨rfl, rfl⟩))⟩
  intro ok
  cases ok.properties (k := .objectProperty) (l := .dataProperty) trivial trivial obj data

/-- The property of a nested annotation needs a declaration, even
when neither annotation value occurs as an entity. -/
theorem nested_annotation {ax : AxiomId → Prop} {p q v c : WfIri}
    (h : ax (.declaration
      (images annotationId [.mk [.mk [] q (.iri v)] p (.iri v)]) .cls c))
    (ok : Typing ax) : Declared ax .annotationProperty q := by
  refine ok.1 _ _ (by decide) ⟨_, h, Or.inr ?_⟩
  refine ⟨annotationId (.mk [.mk [] q (.iri v)] p (.iri v)),
    ⟨_, List.mem_cons_self .., rfl⟩, ?_⟩
  exact .child (y := annotationId (.mk [] q (.iri v)))
    ⟨_, List.mem_cons_self .., rfl⟩ (.here rfl)

#print axioms nested_clash
#print axioms nested_annotation
#print axioms optional
#print axioms punning
#print axioms property_clash
#print axioms class_datatype_clash
#print axioms annotation_iris

end L4Factoidal.OWL.Struct.DL.EntityTypingTests
