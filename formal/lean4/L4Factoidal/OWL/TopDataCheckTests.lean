import L4Factoidal.OWL.TopDataCheck

/-! Boundary controls for the §11.2 owl:topDataProperty restriction.
Arity, reserved names in other positions and datatype scope are separate. -/
namespace L4Factoidal.OWL.TopDataCheck.Tests
open Struct Struct.Structural Struct.DL L4Factoidal.RDF

private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def c : ClassExpr := .cls DS.thing
private def d : DataRange := .datatype xsdString
private def lit : WfLiteral := ⟨⟨"test", xsdString, none, none⟩, rfl⟩
private def explicit : Ontology := { axioms := [.declaration [] .dataProperty DS.topData] }
private def inclusion : Ontology := { axioms := [.subDataPropertyOf [] p DS.topData] }

/-- The typing declaration from Table 5 does not introduce a member of
Ax. An explicit occurrence in a declaration in Ax is checked. -/
theorem declarations :
    Declared (ontologyId inclusion.written).axioms .dataProperty DS.topData ∧
    check inclusion = true ∧ check explicit = false := by
  exact ⟨.inl (.inl rfl), by decide +kernel, by decide +kernel⟩

private def accepts (a : Axiom) := check { axioms := [a] }

-- Only the superproperty of SubDataPropertyOf is exempt.
#guard accepts (.subDataPropertyOf [] DS.bottomData DS.topData)
#guard !accepts (.subDataPropertyOf [] DS.topData p)
#guard !accepts (.subDataPropertyOf [] DS.topData DS.topData)

-- An IRI in an annotation is not a data property occurrence.
#guard check { axioms := [
  .annotationAssertion [] p (.named DS.topData) (.iri DS.topData),
  .annotationPropertyDomain [] p DS.topData,
  .annotationPropertyRange [] p DS.topData,
  .declaration [.mk [.mk [] q (.iri DS.topData)] q (.iri DS.topData)] .dataProperty p] }

-- Exercise each remaining immediate data property position separately.
private def roots (t : WfIri) : List Axiom := [
  .equivalentDataProperties [] [p, t],
  .disjointDataProperties [] [t, p],
  .dataPropertyDomain [] t c,
  .dataPropertyRange [] t d,
  .functionalDataProperty [] t,
  .hasKey [] c [] [p, t],
  .dataPropertyAssertion [] t (.named p) lit,
  .negativeDataPropertyAssertion [] t (.named p) lit]

#guard (roots DS.topData).all fun a => !accepts a
#guard (roots q).all accepts

-- Multi-property data restrictions are inspected at all coordinates,
-- independently of whether a matching data range arity is available.
private def restrictions (t : WfIri) : List ClassExpr := [
  .dataSomeValuesFrom [p, t] d,
  .dataAllValuesFrom [p, t, p] d,
  .dataHasValue t lit,
  .dataMinCard 0 t none,
  .dataMaxCard 1 t (some d),
  .dataExactCard 0 t (some d)]

private def contexts (x : ClassExpr) : List Axiom := [
  .subClassOf [] x c,
  .subClassOf [] c (.complement x),
  .equivalentClasses [] [c, .union [c, x]],
  .disjointClasses [] [.intersection [c, x], c],
  .disjointUnion [] p [c, .someValuesFrom (.prop q) x],
  .objectPropertyDomain [] (.inverse q) (.allValuesFrom (.prop q) x),
  .objectPropertyRange [] (.prop q) (.minCard 1 (.inverse q) (some x)),
  .dataPropertyDomain [] p (.maxCard 0 (.prop q) (some x)),
  .hasKey [] (.exactCard 1 (.prop q) (some x)) [.prop q] [p],
  .classAssertion [] x (.named p)]

#guard ((restrictions DS.topData).flatMap contexts).all fun a => !accepts a
#guard ((restrictions DS.bottomData).flatMap contexts).all accepts

private def nested : Ontology := { axioms := [
  .hasKey [] (.maxCard 0 (.inverse q) (some (.dataAllValuesFrom [DS.topData] d))) [] [p]] }

theorem nested_failure : check nested = false := by
  let inner := ClassExpr.dataAllValuesFrom [DS.topData] d
  let outer := ClassExpr.maxCard 0 (.inverse q) (some inner)
  rw [Bool.eq_false_iff, ne_eq, check_iff]
  intro ok
  have allowed : Position.InClass Position.topDataRoot (classId outer) :=
    (ok _ ⟨.hasKey [] outer [] [p], List.mem_cons_self, rfl⟩).2
  exact (class_iff _).mpr allowed
    (.child ⟨inner, rfl, rfl⟩ (.here ⟨rfl, List.mem_cons_self⟩))

theorem presentation (o : Ontology) :
    check { o with axioms := o.axioms.reverse ++ o.axioms } = check o := by
  apply check_congr
  simp [ontologyId, Ontology.written]

theorem nested_presentation (x y : ClassExpr) :
    accepts (.subClassOf [] c (.union [x, y, y])) =
    accepts (.subClassOf [] c (.union [y, x])) := by
  have same : classId (.union [x, y, y]) = classId (.union [y, x]) := by
    rw [classId_eq_iff]
    refine ⟨rfl, ?_⟩
    funext z
    simp [classView, image, members, or_comm]
  apply check_congr
  funext z
  simp [ontologyId, Ontology.written, image, axiomId, same]

variable {Id V : Type} {F : Family Id} {root child : Id} {standard : DS.DatatypeMap V}

theorem imported (h : F.doc child = explicit.written) (edge : F.edge root child) :
    ¬ F.Conditions standard root :=
  imports_failure declarations.2.2 h (.step .self edge)

#print axioms declarations
#print axioms nested_failure
#print axioms presentation
#print axioms nested_presentation
#print axioms imported
end L4Factoidal.OWL.TopDataCheck.Tests
