/-
Controls on the composed named-graph and Direct Semantics clients.
-/
import L4Factoidal.OWL.MappingDirectCheck

namespace L4Factoidal.OWL.Mapping.DirectCheck.Tests
open L4Factoidal.RDF Struct Struct.Structural

private def i : WfIri := ⟨"urn:premise", rfl⟩
private def j : WfIri := ⟨"urn:goal", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def x : WfIri := ⟨"urn:x", rfl⟩
private def y : WfIri := ⟨"urn:y", rfl⟩
private def z : WfIri := ⟨"urn:z", rfl⟩
private def premise := typeTriple (.iri i) owlOntology
private def goal := typeTriple (.iri j) owlOntology
private def obj := typeTriple (.iri p) owlObjectProperty
private def data := typeTriple (.iri p) owlDatatypeProperty
private def functional := typeTriple (.iri p) owlFunctionalProperty
private def transitive := typeTriple (.iri p) owlTransitiveProperty
private def asymmetric := typeTriple (.iri p) owlAsymmetricProperty
private def same : Triple := ⟨.iri x, owlSameAs, .iri y⟩
private def edge (s t : WfIri) : Triple := ⟨.iri s, p, .iri t⟩
private def lit (n : String) : WfLiteral := ⟨⟨n, xsdInteger, none, none⟩, rfl⟩
private def integer (n : String) : Triple := ⟨.iri x, p, .literal (lit n)⟩

private def check (g : List Triple) := (NamedCheck.read g).map consistency
private def query (g k : List Triple) := do
  let a ← NamedCheck.read g
  let b ← NamedCheck.read k
  return entailment a b

-- A general witness wins even if the empty ontology also has a
-- datatype-dependent witness. Preserve the probe's evidence label.
#guard check [premise] == some (.general .singletonModel)
#guard ((check [premise]).map Evidence.description) ==
  some (reprStr StructuralCheck.Evidence.singletonModel)
#guard check [premise, obj, asymmetric, edge x y, edge y x] == some (.general .clash)
#guard query [premise, obj, transitive, edge x y, edge y z] [goal, obj, edge x z] ==
  some (.general .consequence)
#guard query [premise] [goal, same] == some (.general .countermodel)

-- Functional dependence on the numeric values requires the datatype
-- laws. Different spellings of the same integer cannot supply a clash.
private def bad := [premise, data, functional, integer "1", integer "2"]
#guard check bad == some (.conditional .numericClash)
#guard (check bad).map Evidence.description == some (reprStr DatatypeCheck.Evidence.numericClash)
#guard (check bad).bind Evidence.answer == some false
#guard match check [premise, data, functional, integer "01", integer "1"] with
  | some e => e.answer != some false
  | none => false

-- A graph outside the reader's domain and an inconclusive result
-- inside the domain are observably different.
#guard (check [premise, ⟨.iri i, owlImports, .iri j⟩]).isNone
#guard (query [premise] [goal, edge x y]).isNone
#guard query [premise] [goal, obj, edge x y] == some (.general .unknown)
#guard (query [premise] [goal, obj, edge x y]).bind Evidence.answer == none

-- This structural example exercises conditional entailment without
-- assuming the named-graph reader supports a restriction blank node.
private def exactTwo : Ontology :=
  { axioms := [.classAssertion [] (.dataExactCard 2 p (some (.datatype xsdBoolean))) (.named x)] }
private def trueFact : Ontology :=
  { axioms := [.dataPropertyAssertion [] p (.named x) trueLiteral] }

#guard consistency exactTwo == .conditional .booleanModel
#guard entailment exactTwo trueFact == .conditional .booleanConsequence
#guard entailment { exactTwo with imports := [j] } trueFact == .general .unknown

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
variable (fetch : WfIri → Option GraphDen)

private def emptyDoc : Ontology := { iri := some i }
private def goalDoc : Ontology :=
  { iri := some j, axioms := [.sameIndividual [] [.named x, .named y]] }

private theorem empty_scope : StructuralCheck.InScope v emptyDoc := by
  intro a ha
  exact False.elim (List.not_mem_nil ha)

/-- Two successful graph mappings and an actual non-entailment.
The empty premise permits a model separating the two names. -/
theorem separate_names :
    Maps fetch (.ofList [premise]) (ofDeclarations []) (emptyDoc.denote axiomId annotationId) ∧
    Maps fetch (.ofList [goal, same]) (ofDeclarations []) (goalDoc.denote axiomId annotationId) ∧
    ¬ DS.Entails v emptyDoc.written.axioms goalDoc.written.axioms := by
  have h := entailment_sound v fetch (g := [premise]) (k := [goal, same]) (q := goalDoc)
    (b := false) rfl rfl (empty_scope v) True.intro rfl
  exact ⟨h.1, h.2.1, fun ent => Bool.false_ne_true (h.2.2.mpr ent)⟩

theorem empty_model :
    Maps fetch (.ofList [premise]) (ofDeclarations []) (emptyDoc.denote axiomId annotationId) ∧
    DS.Satisfiable v emptyDoc.written.axioms := by
  have h := consistency_sound v fetch (g := [premise]) (b := true) rfl
    (empty_scope v) True.intro rfl
  exact ⟨h.1, h.2.mp rfl⟩

private def badDoc : Ontology :=
  { iri := some i
    axioms := [.declaration [] .dataProperty p, .functionalDataProperty [] p,
      .dataPropertyAssertion [] p (.named x) (lit "1"),
      .dataPropertyAssertion [] p (.named x) (lit "2")] }

/-- The map hypothesis used for a numeric clash remains explicit. -/
theorem numeric_clash (scope : StructuralCheck.InScope v badDoc)
    (fallback : StructuralCheck.consistency badDoc = .unknown)
    (numbers : ∃ e, DS.Numeric.Agrees D e) :
    Maps fetch (.ofList bad) (ofDeclarations []) (badDoc.denote axiomId annotationId) ∧
    ¬ DS.Satisfiable v badDoc.written.axioms := by
  have eq : consistency badDoc = .conditional .numericClash := by
    rw [consistency, fallback]
    decide +kernel
  have h := consistency_sound v fetch (g := bad) (o := badDoc) (b := false) rfl scope
    (by rw [eq]; exact numbers) (by rw [eq]; rfl)
  exact ⟨h.1, fun model => Bool.false_ne_true (h.2.mpr model)⟩

#print axioms numeric_clash
#print axioms separate_names
#print axioms empty_model

end L4Factoidal.OWL.Mapping.DirectCheck.Tests
