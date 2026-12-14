/- Structural Specification §11.2, datatype restrictions on axiom closures. -/
import L4Factoidal.OWL.GlobalDatatypes

namespace L4Factoidal.OWL.Struct.DL.DatatypeTests
open L4Factoidal.RDF Structural Datatype

private def noAnn : Annotations := fun _ => False

private def definition (x y : WfIri) : AxiomId :=
  .datatypeDefinition noAnn x (rangeId (.datatype y))

variable {standard : WfIri → Prop} {x y : WfIri}

/-- One custom datatype defined in terms of one standard datatype. -/
theorem valid_alias (ne : x ≠ DS.rdfsLiteral) (custom : ¬ standard x)
    (supported : standard y) (ny : y ≠ DS.rdfsLiteral) :
    Datatypes standard (fun a => a = definition x y) := by
  have distinct : x ≠ y := fun e => custom (e.symm ▸ supported)
  constructor
  · rintro d ⟨a, rfl, h⟩
    have either : d = x ∨ d = y := by
      rcases h with (e | hr) | ⟨_, hn, _⟩
      · exact .inl e
      · exact .inr (inRange_datatype.mp hr)
      · exact False.elim hn
    rcases either with eq | eq <;> subst d
    · exact .inr (.inr ⟨ne, custom, _, ⟨rfl, noAnn, _, rfl⟩, fun _ hb => hb.1⟩)
    · refine .inr (.inl ⟨ny, supported, ?_⟩)
      rintro b ⟨rfl, ns, r, e⟩
      exact distinct (AxiomId.datatypeDefinition.inj e).2.1
  · apply ordered_iff_acyclic.mpr
    have endpoints {i j} (h : Path (fun a => a = definition x y) i j) :
        i = y ∧ j = x := by
      induction h with
      | edge e =>
        obtain ⟨ns, r, eq, hr⟩ := e
        unfold definition at eq
        cases eq
        exact ⟨inRange_datatype.mp hr, rfl⟩
      | trans _ _ a b => exact ⟨a.1, b.2⟩
    intro i cycle
    obtain ⟨iy, ix⟩ := endpoints cycle
    exact distinct (ix.symm.trans iy)

/-- Repeating the same written definition leaves a singleton set
of structural identities. -/
theorem repeated_definition (ne : x ≠ DS.rdfsLiteral) (custom : ¬ standard x)
    (supported : standard y) (ny : y ≠ DS.rdfsLiteral) :
    Datatypes standard (images axiomId
      [.datatypeDefinition [] x (.datatype y), .datatypeDefinition [] x (.datatype y)]) := by
  have same : images axiomId
      [.datatypeDefinition [] x (.datatype y), .datatypeDefinition [] x (.datatype y)] =
      (fun a => a = definition x y) := by
    funext i
    simp [images, image, members, axiomId, definition, eq_comm]
    rw [show image annotationId (members []) = noAnn by
      funext j
      simp [image, members, noAnn]]
  rw [same]
  exact valid_alias ne custom supported ny

-- An explicit declaration alone cannot supply the definition.
theorem missing_definition (ne : x ≠ DS.rdfsLiteral) (ns : ¬ standard x) :
    ¬ Datatypes standard (fun a => a = .declaration noAnn .datatype x) := by
  intro h
  obtain ⟨_, rfl, _, _, e⟩ := h.required ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩ ne ns
  cases e

-- A direct cycle through a nested range and a two-step cycle.
theorem nested_cycle : ¬ Datatypes standard (fun a =>
    a = .datatypeDefinition noAnn x (rangeId (.complement (.datatype x)))) := by
  intro h
  apply h.acyclic x
  exact .edge ⟨noAnn, _, rfl, .child (y := rangeId (.datatype x))
    ⟨.datatype x, rfl, rfl⟩ (.here rfl)⟩

theorem mutual_cycle : ¬ Datatypes standard (fun a => a = definition x y ∨ a = definition y x) := by
  intro h
  apply h.acyclic x
  exact .trans (y := y)
    (.edge ⟨noAnn, _, .inr rfl, inRange_datatype.mpr rfl⟩)
    (.edge ⟨noAnn, _, .inl rfl, inRange_datatype.mpr rfl⟩)

-- Multiple definitions cannot evade the ban on defining built-ins.
theorem standard_redefinition (z : WfIri) (s : standard x) :
    ¬ Datatypes standard (fun a => a = definition x y ∨ a = definition x z) := by
  intro h
  exact (h.custom (d := x) ⟨.inl rfl, noAnn, _, rfl⟩).2 s

theorem literal_redefinition : ¬ Datatypes standard (fun a => a = definition DS.rdfsLiteral y) := by
  intro h
  exact (h.custom (d := DS.rdfsLiteral) ⟨rfl, noAnn, _, rfl⟩).1 rfl

-- Even identical ranges cannot rescue two differently annotated definitions.
theorem annotated_definitions (ann : AnnotationId) : ¬ Datatypes standard (fun a =>
    a = definition x y ∨
    a = .datatypeDefinition (fun t => t = ann) x (rangeId (.datatype y))) := by
  intro h
  have e := h.unique (d := x) ⟨.inl rfl, noAnn, _, rfl⟩
    ⟨.inr rfl, (fun t => t = ann), _, rfl⟩
  have clash : noAnn = (fun t => t = ann) := congrArg annotations e
  exact (congrFun clash ann).mpr rfl

-- A tagged literal contributes rdf:PlainLiteral after §5.7 expansion.
private def tagged : WfLiteral := ⟨⟨"hola", rdfLangString, some "es", none⟩, rfl⟩

theorem tagged_assertion (p i : WfIri) : inAxiom (.dataPropertyAssertion noAnn p (.named i)
    (literalId tagged)) DS.rdfPlainLiteral := .inl rfl

theorem nested_literal (p : WfIri) :
    inClass (classId (.complement (.dataHasValue p tagged))) DS.rdfPlainLiteral :=
  .child (y := classId (.dataHasValue p tagged))
    ⟨.dataHasValue p tagged, rfl, rfl⟩ (.here rfl)

theorem facet_literal (base f : WfIri) (l : WfLiteral) :
    inRange (rangeId (.restriction base [(f,l)])) (DS.literalTerm l).1 :=
  .here (.inr ⟨facetId (f,l), ⟨(f,l), List.mem_cons_self, rfl⟩, rfl⟩)

theorem annotated_declaration (p i : WfIri) :
    inAxiom (.declaration (fun ann => ann = annotationId
      (.mk [.mk [] p (.lit tagged)] p (.iri i))) .cls i) DS.rdfPlainLiteral :=
  .inr ⟨_, rfl, .child (y := annotationId (.mk [] p (.lit tagged)))
    ⟨.mk [] p (.lit tagged), List.mem_cons_self, rfl⟩ (.here rfl)⟩

theorem class_declaration (p i : WfIri) : ¬ inAxiom (.declaration noAnn .cls i) p := by
  rintro (⟨e, _⟩ | ⟨_, hn, _⟩)
  · cases e
  · exact hn

/-- An annotation on a definition contributes to the vocabulary
of Ax, without introducing a dependency in the defining range. -/
theorem annotation_scope (p : WfIri) :
    let ax := fun a => a = AxiomId.datatypeDefinition
      (fun t => t = annotationId (.mk [] p (.lit tagged))) x (rangeId (.datatype xsdString))
    occurs ax DS.rdfPlainLiteral ∧ ¬ dependency ax DS.rdfPlainLiteral x := by
  intro ax
  constructor
  · exact ⟨_, rfl, .inr ⟨_, rfl, .here rfl⟩⟩
  · rintro ⟨ns, r, eq, hr⟩
    unfold ax at eq
    cases eq
    exact (by decide : DS.rdfPlainLiteral ≠ xsdString) (inRange_datatype.mp hr)

/-! ## §11.2 TaxNumber example

Both SSN and TIN use xsd:string, and their pattern literals use
rdf:PlainLiteral after §5.7 expansion. The two share a rank so neither
needs to precede the other. -/

private def ssn : WfIri := ⟨"urn:a:SSN", rfl⟩
private def tin : WfIri := ⟨"urn:a:TIN", rfl⟩
private def tax : WfIri := ⟨"urn:a:TaxNumber", rfl⟩
private def pattern : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#pattern", rfl⟩

private def bare (s : String) : WfLiteral :=
  ⟨⟨s ++ "@", DS.rdfPlainLiteral, none, none⟩, rfl⟩

private def restricted (s : String) : RangeId :=
  rangeId (.restriction xsdString [(pattern, bare s)])

private def taxUnion : RangeId := rangeId (.union [.datatype ssn, .datatype tin])

private def taxDefinitions (a : AxiomId) : Prop :=
  a = .datatypeDefinition noAnn ssn (restricted "[0-9]{3}-[0-9]{2}-[0-9]{4}") ∨
  a = .datatypeDefinition noAnn tin (restricted "[0-9]{11}") ∨
  a = .datatypeDefinition noAnn tax taxUnion

private def rank (d : WfIri) : Nat :=
  if d = tax then 2 else if d = ssn ∨ d = tin then 1 else 0

private theorem restricted_rank {s : String} (h : inRange (restricted s) x) : rank x = 0 := by
  cases h with
  | child mem _ => obtain ⟨_, absurd, _⟩ := mem; exact False.elim absurd
  | here e =>
    rcases e with eq | ⟨p, ⟨q, mem, rfl⟩, eq⟩
    · subst x
      decide
    · have sole : q = (pattern, bare s) := List.mem_singleton.mp mem
      subst q
      have plain : x = DS.rdfPlainLiteral := eq
      rw [plain]
      decide

private theorem union_rank (h : inRange taxUnion x) : rank x = 1 := by
  cases h with
  | here absurd => exact False.elim absurd
  | child mem next =>
    obtain ⟨r, member, rfl⟩ := mem
    have either : r = .datatype ssn ∨ r = .datatype tin := by
      change r ∈ [DataRange.datatype ssn, .datatype tin] at member
      simpa using member
    rcases either with rfl | rfl <;> rw [inRange_datatype.mp next] <;> decide

theorem tax_order : Ordered taxDefinitions := by
  apply ordered_of_rank rank
  rintro i j ⟨_, _, one | two | three, h⟩
  · cases one
    rw [restricted_rank h]
    decide
  · cases two
    rw [restricted_rank h]
    decide
  · cases three
    rw [union_rank h]
    decide

/-- A reverse reference from SSN to TaxNumber creates a cycle
through the union, independently of the uniqueness restriction. -/
theorem tax_reverse :
    ¬ Ordered (fun a => taxDefinitions a ∨ a = definition ssn tax) := by
  intro order
  apply ordered_iff_acyclic.mp order ssn
  exact .trans (y := tax)
    (.edge ⟨noAnn, taxUnion, .inl (.inr (.inr rfl)),
      .child (y := rangeId (.datatype ssn))
        ⟨.datatype ssn, List.mem_cons_self, rfl⟩ (.here rfl)⟩)
    (.edge ⟨noAnn, _, .inr rfl, inRange_datatype.mpr rfl⟩)

#print axioms tax_order
#print axioms tax_reverse
#print axioms valid_alias
#print axioms repeated_definition
#print axioms annotation_scope
#print axioms missing_definition
#print axioms nested_cycle
#print axioms mutual_cycle
#print axioms standard_redefinition
#print axioms literal_redefinition
#print axioms annotated_definitions
#print axioms tagged_assertion
#print axioms nested_literal
#print axioms facet_literal
#print axioms annotated_declaration
#print axioms class_declaration

end L4Factoidal.OWL.Struct.DL.DatatypeTests
