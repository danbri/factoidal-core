/-
OWL 2 Structural Specification §2.1 examples and controls for
ordered associations, nested sets, annotations and literal identity.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
-/
import L4Factoidal.OWL.StructureEquivalenceRefinement

namespace L4Factoidal.OWL.Struct.Structural.Tests
open L4Factoidal.RDF

private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def r : WfIri := ⟨"urn:r", rfl⟩
private def s : WfIri := ⟨"urn:s", rfl⟩
private def person : ClassExpr := .cls ⟨"urn:Person", rfl⟩
private def animal : ClassExpr := .cls ⟨"urn:Animal", rfl⟩

private theorem images_swap {α β : Type} (f : α → β) (x y : α) :
    images f [x, y, y] = images f [y, x] := by
  funext b
  simp [images, image, members, or_comm]

/-- Both examples in §2.1 about operand order and duplicates. -/
theorem person_animal :
    classId (.union [person, animal, animal]) = classId (.union [animal, person]) := by
  rw [classId_eq_iff]
  exact ⟨rfl, images_swap _ _ _⟩

/-- The third §2.1 example distinguishes structural and semantic
equivalence. A union with a complement still has a union root. -/
theorem excluded_middle :
    classId (.union [person, .complement person]) ≠ classId (.cls DS.thing) := by
  intro h
  cases ((classId_eq_iff _ _).mp h).1

/-- Sets are not associative operators on syntax. An inner union is
a distinct child even if flattening it preserves the class extension. -/
theorem nesting_matters :
    classId (.union [person, .union [person, animal]]) ≠ classId (.union [person, animal]) := by
  intro h
  obtain ⟨c, hc, eq⟩ := ((union_eq_iff _ _).mp h).1 (.union [person, animal]) (by simp [members])
  simp [members] at hc
  rcases hc with rfl | rfl <;> cases ((classId_eq_iff _ _).mp eq).1

/-- A property restriction whose filler differs only by order and
repetition gives the same nested axiom identity. -/
theorem nested_filler :
    axiomId (.subClassOf [] person (.someValuesFrom (.prop p) (.union [person, animal, animal]))) =
    axiomId (.subClassOf [] person (.someValuesFrom (.prop p) (.union [animal, person]))) := by
  simp only [axiomId, AxiomId.subClassOf.injEq, true_and]
  rw [classId_eq_iff]
  refine ⟨rfl, ?_⟩
  funext id
  simp [classView, image, person_animal]

/-- An unqualified cardinality and a qualification by owl:Thing
have the same extension but different structural associations. -/
theorem optional_filler :
    classId (.minCard 1 (.prop p) none) ≠
      classId (.minCard 1 (.prop p) (some (.cls DS.thing))) := by
  intro h
  have eq := ((classId_eq_iff _ _).mp h).2
  have atThing := congrFun eq (classId (.cls DS.thing))
  simp [classView, image] at atThing

/-- Figure 14. Reversing the chain changes its identity. -/
theorem ordered_chain :
    axiomId (.subObjectPropertyOf [] (.chain [.prop p, .prop q]) (.prop p)) ≠
    axiomId (.subObjectPropertyOf [] (.chain [.prop q, .prop p]) (.prop p)) := by
  rw [Ne, chain_eq_iff]
  intro h
  have eq : p = q := ObjPropExpr.prop.inj (List.cons.inj h).1
  exact (by decide : p ≠ q) eq

/-- Figure 14 also permits repetitions with positional significance. -/
theorem repeated_chain :
    axiomId (.subObjectPropertyOf [] (.chain [.prop p, .prop p, .prop q]) (.prop p)) ≠
    axiomId (.subObjectPropertyOf [] (.chain [.prop p, .prop q]) (.prop p)) := by
  rw [Ne, chain_eq_iff]
  intro h
  exact (by decide : (3 : Nat) ≠ 2) (congrArg List.length h)

/-- Figure 10. The sequence of data property expressions fixes the
coordinates of an n-ary restriction. Extensions may supply such ranges. -/
theorem ordered_data (d : DataRange) :
    classId (.dataSomeValuesFrom [p, q] d) ≠ classId (.dataSomeValuesFrom [q, p] d) := by
  rw [Ne, dataSome_eq_iff]
  exact fun h => (by decide : p ≠ q) (List.cons.inj h.1).1

/-- Figure 14 has separately named associations for the two roles.
Reversal changes the structural identity even when truth is symmetric. -/
theorem inverse_roles :
    axiomId (.inverseObjectProperties [] (.prop p) (.prop q)) ≠
      axiomId (.inverseObjectProperties [] (.prop q) (.prop p)) := by
  simp [axiomId, show p ≠ q by decide]

/-- Figure 18 has two separate unordered sets of properties. -/
theorem key_sets :
    axiomId (.hasKey [] person [.prop p, .prop q] [r, s, r]) =
      axiomId (.hasKey [] person [.prop q, .prop p, .prop q] [s, r]) := by
  simp only [axiomId, AxiomId.hasKey.injEq, true_and]
  constructor <;> funext x <;> simp [members, or_comm, or_left_comm]

private def tagged : WfLiteral := ⟨⟨"Padre de familia", rdfLangString, some "es", none⟩, rfl⟩
private def expanded : WfLiteral := ⟨⟨"Padre de familia@es", DS.rdfPlainLiteral, none, none⟩, rfl⟩
private def integer (s : String) : WfLiteral := ⟨⟨s, xsdInteger, none, none⟩, rfl⟩

/-- §5.7. Expanding a literal abbreviation preserves the identity. -/
theorem tagged_abbreviation :
    axiomId (.dataPropertyAssertion [] p (.named q) tagged) =
      axiomId (.dataPropertyAssertion [] p (.named q) expanded) := rfl

/-- Two lexical forms for the same integer still have different identities. -/
theorem lexical_distinction : literalId (integer "1") ≠ literalId (integer "+1") := by
  intro h
  exact (by decide : "1" ≠ "+1") (congrArg (fun l => l.1.2) h)

/-- Each facet and its restricting literal form a single element of
the set. Permuting those elements preserves the range's identity. -/
theorem facets (x y : WfIri × WfLiteral) :
    rangeId (.restriction xsdInteger [x, y, y]) = rangeId (.restriction xsdInteger [y, x]) := by
  rw [rangeId_eq_iff]
  exact ⟨congrArg (RangeHead.restriction _) (images_swap _ _ _), rfl⟩

/-- The two components of a facet restriction remain paired. -/
theorem facet_pairing :
    let lo : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#minInclusive", rfl⟩
    let hi : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#maxInclusive", rfl⟩
    rangeId (.restriction xsdInteger [(lo, integer "1"), (hi, integer "2")]) ≠
      rangeId (.restriction xsdInteger [(lo, integer "2"), (hi, integer "1")]) := by
  intro lo hi h
  have heads := ((rangeId_eq_iff _ _).mp h).1
  have sets := (RangeHead.restriction.inj heads).2
  have mem := congrFun sets (facetId (lo, integer "1"))
  simp [images, image, members, facetId, show hi ≠ lo by decide,
    show literalId (integer "2") ≠ literalId (integer "1") by decide] at mem

/-- §10. Metadata nested inside an annotation uses the same set rule. -/
theorem nested_annotations (x y : Annotation) :
    annotationId (.mk [x, y, y] p (.lit tagged)) =
      annotationId (.mk [y, x] p (.lit expanded)) :=
  (annotationId_eq_iff _ _ _ _ _ _).mpr ⟨⟨rfl, rfl⟩, images_swap _ _ _⟩

/-- Annotations contribute to structural identity even when ignored
by logical satisfaction. -/
theorem annotated_axiom (a : Annotation) :
    axiomId (.subClassOf [a] person animal) ≠ axiomId (.subClassOf [] person animal) := by
  intro h
  have eq := (AxiomId.subClassOf.inj h).1
  have mem : images annotationId [a] (annotationId a) := ⟨a, by simp [members], rfl⟩
  rw [eq] at mem
  obtain ⟨x, hx, _⟩ := mem
  exact List.not_mem_nil hx

/-- Document IRIs and version IRIs are distinct fields. -/
theorem new_version :
    Ontology.structural { iri := some p, versionIri := some r } ≠
      Ontology.structural { iri := some p, versionIri := some s } := by
  intro h
  exact (by decide : r ≠ s) (Option.some.inj ((Ontology.structural_eq_iff _ _).mp h).2.1)

/-- The two finite presentations have distinct written trees. Their
structural identities in the ontology axiom set nevertheless coincide. -/
theorem equivalent_documents :
    let x := Axiom.classAssertion [] (.union [person, animal, animal]) (.named p)
    let y := Axiom.classAssertion [] (.union [animal, person]) (.named p)
    let a : Ontology := { axioms := [x, y] }
    let b : Ontology := { axioms := [y] }
    a.written ≠ b.written ∧ a.structural = b.structural := by
  intro x y a b
  constructor
  · intro eq
    have mem : a.written.axioms x := List.mem_cons_self
    rw [eq] at mem
    have xy : x = y := List.mem_singleton.mp mem
    have same := (Axiom.classAssertion.inj xy).2.1
    exact (by decide : (3 : Nat) ≠ 2) (congrArg List.length (ClassExpr.union.inj same))
  · exact Ontology.structural_duplicate {} (x := x) (y := y) (by simp [x, y, axiomId, person_animal])

#print axioms person_animal
#print axioms excluded_middle
#print axioms nested_filler
#print axioms optional_filler
#print axioms facet_pairing
#print axioms ordered_chain
#print axioms ordered_data
#print axioms lexical_distinction
#print axioms nested_annotations
#print axioms equivalent_documents

end L4Factoidal.OWL.Struct.Structural.Tests
