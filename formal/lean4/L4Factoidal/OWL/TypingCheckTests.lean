import L4Factoidal.OWL.MappingResolveTyping

/-! Controls on parsed structural trees. Parsing, satisfiability and
conformance test outcomes are independent of these typing results. -/
namespace L4Factoidal.OWL.TypingCheck.Tests
open Struct Struct.Structural Struct.DL L4Factoidal.RDF

private def p : WfIri := ⟨"http://example.org/p3", rfl⟩
private def q : WfIri := ⟨"http://example.org/p5", rfl⟩
private def c : WfIri := ⟨"http://example.org/c3", rfl⟩
private def d : WfIri := ⟨"http://example.org/c4", rfl⟩
private def dp := Axiom.declaration [] .dataProperty p
private def op := Axiom.declaration [] .objectProperty p
private def ap := Axiom.declaration [] .annotationProperty p

private def conflict (o : Ontology) : Bool := !(check o).compatible

private theorem local_failure {o : Ontology} (hit : (check o).compatible = false) :
    ¬ Typing (ontologyId o.written).axioms := extension_failure hit (fun _ h => h)

-- Fragments of the FS2RDF-domain-range-simple-ar and
-- FS2RDF-domain-range-expression-ar functional-style premises.
private def simple : Ontology := { axioms := [dp, .objectPropertyRange [] (.prop p) (.cls c)] }
private def inverse : Ontology := { axioms := [
  .declaration [] .dataProperty q, .objectPropertyDomain [] (.inverse q) (.cls d)] }

private theorem conflict_of_uses {o : Ontology} {i : WfIri}
    (data : Occurs (ontologyId o.written).axioms .dataProperty i)
    (obj : Occurs (ontologyId o.written).axioms .objectProperty i) :
    (check o).compatible = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have ok := (check_spec o).2.1.mp h
  cases (ok _ _ data _ (.inl obj)).1 trivial trivial

theorem simple_hit : (check simple).compatible = false :=
  conflict_of_uses (i := p) (.declaration (anns := images annotationId []) ⟨dp,by simp [simple,Ontology.written],rfl⟩)
    ⟨_,⟨.objectPropertyRange [] (.prop p) (.cls c),by simp [simple,Ontology.written],rfl⟩,.inl (.inl rfl)⟩

theorem inverse_hit : (check inverse).compatible = false :=
  conflict_of_uses (i := q)
    (.declaration (anns := images annotationId [])
      ⟨.declaration [] .dataProperty q,by simp [inverse,Ontology.written],rfl⟩)
    ⟨_,⟨.objectPropertyDomain [] (.inverse q) (.cls d),by simp [inverse,Ontology.written],rfl⟩,
      .inr (.inl rfl)⟩

theorem simple_failure : ¬ Typing (ontologyId simple.written).axioms :=
  local_failure (o := simple) simple_hit

theorem inverse_failure : ¬ Typing (ontologyId inverse.written).axioms :=
  local_failure (o := inverse) inverse_hit

#guard conflict { axioms := [dp, .objectPropertyDomain [] (.prop p) (.cls c)] } == true
#guard conflict { axioms := [ap, .objectPropertyRange [] (.inverse p)
    (.union [.cls c, .cls d])] } == true
#guard conflict { axioms := [op, .dataPropertyDomain [] p (.cls c)] } == true
#guard conflict { axioms := [ap, .dataPropertyRange [] p (.datatype d)] } == true
#guard conflict { axioms := [dp, .annotationPropertyDomain [] p c] } == true
#guard conflict { axioms := [op, .annotationPropertyRange [] p d] } == true

-- A declaration is itself an occurrence. Conversely, the uses
-- alone can require incompatible declarations.
example : conflict { axioms := [ap, op] } = true := by decide +kernel
#guard conflict { axioms := [.dataPropertyDomain [] p (.cls c),
    .annotationPropertyRange [] p d] } == true

#guard conflict { imports := [d], axioms := [dp,
  .objectPropertyDomain [.mk [] q (.iri c)] (.inverse p) (.cls c)] }

-- Punning with a class and a named individual is allowed. The
-- IRI in the range of a different annotation property is untyped.
#guard conflict { axioms := [op, .declaration [] .namedIndividual p, .declaration [] .cls p,
    .objectPropertyDomain [] (.inverse p) (.cls p), .objectPropertyRange [] (.prop p) (.cls p),
    .declaration [] .annotationProperty q, .annotationPropertyRange [] q p] } == false

-- A missing declaration can coexist with compatible uses.
#guard conflict { axioms := [dp, dp, .dataPropertyDomain [] p (.cls c),
    .dataPropertyRange [] p (.datatype d), .objectPropertyRange [] (.inverse q) (.cls c)] } == false

-- An object property buried inside a class expression is still a use.
#guard conflict { axioms := [dp, .subClassOf [] (.cls c) (.hasSelf (.prop p))] } == true

-- Mandatory coverage, compatibility, and the separate optional test.
private def missing : Ontology := { axioms := [.subDataPropertyOf [] p q] }

-- The three class names of FS2RDF-equivalent-classes-3-annotation-ar
-- lack declarations. The rdfs:comment annotation is built in.
private def eqClasses : Ontology := { axioms := [
  .equivalentClasses [] [.cls p, .cls q, .cls c]] }

#guard check eqClasses == ⟨false,true,false⟩

theorem eqClasses_untyped : (check eqClasses).typed = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have ok := (check_iff eqClasses).mp yes
  have occ : Occurs (ontologyId eqClasses.written).axioms .cls p :=
    ⟨_,⟨.equivalentClasses [] [.cls p,.cls q,.cls c],by simp [eqClasses,Ontology.written],rfl⟩,
      ⟨_,⟨.cls p,by simp [members],rfl⟩,.here ⟨rfl,rfl⟩⟩⟩
  rcases ok.1 _ _ (by decide) occ with built | ⟨anns,_,h,eq⟩
  · exact (by decide : ¬ Builtin .cls p) built
  · simp [eqClasses,Ontology.written] at h
    subst_vars
    contradiction

theorem missing_decl : ¬ Typing (ontologyId missing.written).axioms ∧
    ∃ bx, (∀ a, (ontologyId missing.written).axioms a → bx a) ∧ Typing bx := by
  constructor
  · rw [← check_iff]
    decide +kernel
  · exact (check_spec missing).extension.mp (by decide +kernel)

example : check { axioms := [.sameIndividual [] [.named c, .named d]] } =
    ⟨true,true,false⟩ := by decide +kernel
example : check { axioms := [dp,op] } = ⟨true,false,true⟩ := by decide +kernel
example : check { axioms := [.declaration [] .dataProperty DS.topObject] } =
    ⟨true,false,true⟩ := by decide +kernel
#guard check { axioms := [.subClassOf [] (.cls DS.thing) (.cls DS.nothing)] } == ⟨true,true,true⟩
example : check { axioms := [.declaration [] .cls c, .declaration [] .datatype c] } =
    ⟨true,false,true⟩ := by decide +kernel

-- Axiom annotations contribute recursively. Ontology annotations
-- are not members of the axiom closure on which §5.8 is defined.
private def nested : Annotation := .mk [.mk [] q (.iri d)] p (.iri c)
#guard check { axioms := [op, .declaration [nested] .cls c] } == ⟨false,false,false⟩
#guard check { annotations := [nested], axioms := [op] } == ⟨true,true,true⟩
#guard check { axioms := [.declaration [] .annotationProperty p,
    .declaration [] .annotationProperty q, .declaration [nested] .cls c] } == ⟨true,true,true⟩

private def complex : Axiom :=
  .hasKey [] (.minCard 1 (.inverse q)
    (some (.dataSomeValuesFrom [p,p] (.union [.datatype c,.datatype d])))) [.prop q] [p]

#guard check { axioms := [dp,.declaration [] .objectProperty q,
  .declaration [] .datatype c, .declaration [] .datatype d, complex] } == ⟨true,true,true⟩
#guard check { axioms := [dp,.declaration [] .objectProperty q,
  .declaration [] .datatype c, .declaration [] .cls d, complex] } == ⟨false,false,false⟩

theorem presentation (o : Ontology) :
    check { o with axioms := o.axioms.reverse ++ o.axioms } = check o := by
  apply check_congr
  simp [ontologyId, Ontology.written]

variable {Id V : Type} {F : Family Id} {root child : Id} {standard : DS.DatatypeMap V}

-- Even an imported declaration of the missing kind cannot repair a
-- mandatory property disjointness failure in the root.
theorem imports_cannot_repair (h : F.doc root = simple.written) :
    ¬ F.Conditions standard root :=
  imports_failure (o := simple) simple_hit h .self

-- A conflict in an imported document is also fatal to the importer.
theorem imported (h : F.doc child = inverse.written) (edge : F.edge root child) :
    ¬ F.Conditions standard root :=
  imports_failure (o := inverse) inverse_hit h (.step .self edge)

#print axioms simple_hit
#print axioms inverse_hit
#print axioms eqClasses_untyped
#print axioms simple_failure
#print axioms inverse_failure
#print axioms missing_decl
#print axioms presentation
#print axioms imports_cannot_repair
#print axioms imported
end L4Factoidal.OWL.TypingCheck.Tests
