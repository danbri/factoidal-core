/-
OWL 2 Profiles §§3.2, 6.2. Controls for the QL local axiom grammar
and its relationship to the executable checks on written syntax.
-/
import L4Factoidal.OWL.ProfileQLRefinement

namespace L4Factoidal.OWL.Profiles.QL.Tests
open L4Factoidal.RDF Struct

private def a : WfIri := ⟨"urn:A", rfl⟩
private def b : WfIri := ⟨"urn:B", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def x : Individual := .named ⟨"urn:x", rfl⟩

/-- An object existential with a class filler may occur on the right.
On the left that class must be owl:Thing. Inverses are admitted. -/
theorem existential (r : ObjPropExpr) (c : WfIri) :
    AxiomOk (.subClassOf [] (.cls a) (.someValuesFrom r (.cls c))) ∧
    (AxiomOk (.subClassOf [] (.someValuesFrom r (.cls c)) (.cls a)) ↔ c.val = owlThing) := by
  refine ⟨.subClassOf .cls (.someClass ⟨c, rfl⟩), ?_⟩
  constructor
  · intro h
    cases h with
    | subClassOf sub _ =>
      cases sub with
      | someThing top =>
        obtain ⟨_, eq, thing⟩ := top
        cases eq
        exact thing
  · exact fun top => .subClassOf (.someThing ⟨c, rfl, top⟩) .cls

theorem class_positions :
    let c := ClassExpr.complement (.cls b)
    AxiomOk (.objectPropertyDomain [] (.inverse p) c) ∧
    AxiomOk (.objectPropertyRange [] (.prop p) c) ∧
    AxiomOk (.dataPropertyDomain [] p c) ∧
    ¬ AxiomOk (.equivalentClasses [] [.cls a, c]) ∧
    ¬ AxiomOk (.disjointClasses [] [c, .cls a]) ∧
    ¬ AxiomOk (.classAssertion [] c x) := by
  simp only [← qlAxiom_iff]
  decide +kernel

/-- The formal productions omit irreflexivity despite the §3.1 list. -/
theorem property_characteristics (r : ObjPropExpr) :
    AxiomOk (.objectPropertyCharacteristic [] .reflexive r) ∧
    AxiomOk (.objectPropertyCharacteristic [] .symmetric r) ∧
    AxiomOk (.objectPropertyCharacteristic [] .asymmetric r) ∧
    ¬ AxiomOk (.objectPropertyCharacteristic [] .irreflexive r) := by
  refine ⟨.objectPropertyCharacteristic (.inl rfl),
    .objectPropertyCharacteristic (.inr (.inl rfl)),
    .objectPropertyCharacteristic (.inr (.inr rfl)), ?_⟩
  intro h
  cases h with
  | objectPropertyCharacteristic hc => simp [Characteristic] at hc

theorem no_chain (r s t : ObjPropExpr) :
    AxiomOk (.subObjectPropertyOf [] (.single r) s) ∧
    ¬ AxiomOk (.subObjectPropertyOf [] (.chain [r, s]) t) :=
  ⟨.subObjectPropertyOf, by intro h; cases h⟩

/-- DataSomeValuesFrom takes one property, even inside a superclass. -/
theorem data_positions :
    let r := DataRange.intersection [.datatype xsdString, .datatype xsdInteger]
    AxiomOk (.dataPropertyRange [] p r) ∧
    AxiomOk (.subClassOf [] (.dataSomeValuesFrom [p] r) (.cls a)) ∧
    ¬ AxiomOk (.subClassOf [] (.cls a) (.dataSomeValuesFrom [p, p] r)) ∧
    ¬ AxiomOk (.dataPropertyRange [] p (.datatype xsdBoolean)) := by
  simp only [← qlAxiom_iff]
  decide +kernel

theorem individuals :
    AxiomOk (.differentIndividuals [] [x, .named b]) ∧
    ¬ AxiomOk (.differentIndividuals [] [x, .anon "b"]) ∧
    ¬ AxiomOk (.sameIndividual [] [x, .named b]) ∧
    ¬ AxiomOk (.classAssertion [] (.cls a) (.anon "x")) ∧
    ¬ AxiomOk (.objectPropertyAssertion [] (.inverse p) x (.anon "y")) ∧
    ¬ AxiomOk (.negativeObjectPropertyAssertion [] (.prop p) x (.named b)) := by
  simp only [← qlAxiom_iff]
  decide +kernel

theorem datatype_names :
    AxiomOk (.declaration [] .datatype a) ∧
    AxiomOk (.datatypeDefinition [] a (.datatype xsdString)) ∧
    ¬ AxiomOk (.dataPropertyRange [] p (.datatype a)) ∧
    ¬ AxiomOk (.declaration [] .datatype xsdBoolean) ∧
    ¬ AxiomOk (.declaration [] .datatype rdfLangString) := by
  simp only [← qlAxiom_iff]
  decide +kernel

theorem data_assertions :
    let tag : WfLiteral := ⟨⟨"chat", rdfLangString, some "fr", none⟩, rfl⟩
    let dir : WfLiteral := ⟨⟨"chat", rdfDirLangString, some "fr", some .ltr⟩, rfl⟩
    AxiomOk (.dataPropertyAssertion [] p x tag) ∧
    ¬ AxiomOk (.dataPropertyAssertion [] p x dir) ∧
    ¬ AxiomOk (.dataPropertyAssertion [] p (.anon "x") tag) ∧
    ¬ AxiomOk (.negativeDataPropertyAssertion [] p x tag) := by
  simp only [← qlAxiom_iff]
  decide +kernel

/-- The grammar consumes written operands. Distinctness of structural
identities for UML multiplicity is a separate check. -/
theorem written_arity (r : ObjPropExpr) :
    AxiomOk (.equivalentObjectProperties [] [r, r]) ∧
    ¬ AxiomOk (.equivalentObjectProperties [] [r]) := by
  refine ⟨.equivalentObjectProperties (by simp), ?_⟩
  intro h
  cases h with
  | equivalentObjectProperties n => simp at n

theorem order_and_duplicates (u v : Axiom) :
    inQL { axioms := [u, v, u] } = inQL { axioms := [v, u] } := by
  apply inQL_congr
  funext a
  apply propext
  simp [Ontology.written, or_comm]

#print axioms existential
#print axioms class_positions
#print axioms property_characteristics
#print axioms no_chain
#print axioms data_positions
#print axioms individuals
#print axioms datatype_names
#print axioms data_assertions
#print axioms written_arity
#print axioms order_and_duplicates

end L4Factoidal.OWL.Profiles.QL.Tests
