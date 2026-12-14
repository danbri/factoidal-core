/-
Controls for OWL 2 Profiles §§2.2.1–2.2.5 and 6.1. These concern local
productions on written operands. The inputs need no parser or reasoner.
-/
import L4Factoidal.OWL.ProfileELRefinement

namespace L4Factoidal.OWL.Profiles.EL.Tests
open L4Factoidal.RDF Struct

private def u : WfIri := ⟨"urn:u", rfl⟩
private def v : WfIri := ⟨"urn:v", rfl⟩
private def p : ObjPropExpr := .prop u
private def q : ObjPropExpr := .prop v
private def a : Individual := .named u
private def b : Individual := .named v
private def c : ClassExpr := .cls u
private def d : ClassExpr := .someValuesFrom p (.intersection [.oneOf [a], .hasSelf q])
private def text : WfLiteral := Literal.string "book"
private def tag : WfLiteral := ⟨⟨"book", rdfLangString, some "en", none⟩, rfl⟩
private def directional : WfLiteral := ⟨⟨"book", rdfDirLangString, some "en", some .ltr⟩, rfl⟩
private def bool : WfLiteral := ⟨⟨"true", xsdBoolean, none, none⟩, rfl⟩

/-- Both key property lists in §6.1 use zero-or-more repetitions. -/
theorem empty_key {anns : List Annotation} {ce : ClassExpr} (h : CE ce) :
    AxiomOk (.hasKey anns ce [] []) :=
  .hasKey h (by simp)

/-- Two occurrences suffice in the written production, even if the
structural set of operands has only one member. -/
theorem written_arity {anns : List Annotation} {ce : ClassExpr} (h : CE ce) :
    AxiomOk (.equivalentClasses anns [ce, ce]) ∧ ¬ AxiomOk (.equivalentClasses anns [ce]) := by
  constructor
  · exact .equivalentClasses (by simp) (by simpa using h)
  · intro one
    cases one with
    | equivalentClasses count _ => simp at count

theorem inverse_in_chain {anns : List Annotation} {ps : List ObjPropExpr} {sup : ObjPropExpr}
    {r : WfIri} (inv : ObjPropExpr.inverse r ∈ ps) :
    ¬ AxiomOk (.subObjectPropertyOf anns (.chain ps) sup) := by
  intro h
  obtain ⟨_, e⟩ := (chain_iff.mp h).1.2 _ inv
  contradiction

/-- Examples across all local axiom productions. -/
private def permitted : List Axiom :=
  [.declaration [] .datatype u,
   .declaration [] .datatype xsdString,
   .subClassOf [] d (.dataHasValue v text),
   .equivalentClasses [] [c, d],
   .disjointClasses [] [c, .hasValue p b],
   .subObjectPropertyOf [] (.single p) q,
   .subObjectPropertyOf [] (.chain [p, q]) q,
   .equivalentObjectProperties [] [p, q],
   .objectPropertyDomain [] p d,
   .objectPropertyRange [] q d,
   .objectPropertyCharacteristic [] .reflexive p,
   .objectPropertyCharacteristic [] .transitive q,
   .subDataPropertyOf [] u v,
   .equivalentDataProperties [] [u, v],
   .dataPropertyDomain [] u d,
   .dataPropertyRange [] v (.intersection [.datatype xsdString, .oneOf [tag]]),
   .functionalDataProperty [] u,
   .datatypeDefinition [] v (.oneOf [text]),
   .hasKey [] d [q] [u],
   .sameIndividual [] [a, b],
   .differentIndividuals [] [a, b],
   .classAssertion [] (.dataSomeValuesFrom [u] (.datatype xsdInteger)) a,
   .objectPropertyAssertion [] p a b,
   .negativeObjectPropertyAssertion [] q b a,
   .dataPropertyAssertion [] u a tag,
   .negativeDataPropertyAssertion [] v b text,
   .annotationAssertion [] u a (.iri v),
   .subAnnotationPropertyOf [] u v,
   .annotationPropertyDomain [] u v,
   .annotationPropertyRange [] u v]

theorem accepted : AxiomSet (fun ax => ax ∈ permitted) :=
  (elAxiomSet_iff permitted).mp (by decide +kernel)

private def forbidden : List Axiom :=
  [.declaration [] .datatype xsdBoolean,
   .declaration [] .datatype rdfLangString,
   .declaration [] .datatype rdfDirLangString,
   .subClassOf [] c (.union [c,d]),
   .equivalentClasses [] [c],
   .disjointClasses [] [c, .oneOf [a,b]],
   .disjointUnion [] u [c,d],
   .subObjectPropertyOf [] (.chain [p]) q,
   .subObjectPropertyOf [] (.chain [.inverse u, p]) q,
   .subObjectPropertyOf [] (.single p) (.inverse v),
   .equivalentObjectProperties [] [p, .inverse u],
   .disjointObjectProperties [] [p,q],
   .inverseObjectProperties [] p q,
   .objectPropertyCharacteristic [] .functional p,
   .objectPropertyCharacteristic [] .inverseFunctional p,
   .objectPropertyCharacteristic [] .symmetric p,
   .objectPropertyCharacteristic [] .asymmetric p,
   .objectPropertyCharacteristic [] .irreflexive p,
   .objectPropertyDomain [] (.inverse u) d,
   .objectPropertyRange [] p (.allValuesFrom p c),
   .equivalentDataProperties [] [u],
   .disjointDataProperties [] [u, v],
   .dataPropertyRange [] u (.oneOf [text,tag]),
   .dataPropertyRange [] u (.datatype xsdDouble),
   .datatypeDefinition [] v (.restriction xsdInteger []),
   .hasKey [] d [.inverse u] [v],
   .sameIndividual [] [a, .anon "x"],
   .differentIndividuals [] [b],
   .classAssertion [] d (.anon "x"),
   .objectPropertyAssertion [] p (.anon "x") b,
   .negativeObjectPropertyAssertion [] p a (.anon "x"),
   .dataPropertyAssertion [] u a bool,
   .negativeDataPropertyAssertion [] u b directional]

theorem rejected : ∀ ax ∈ forbidden, ¬ AxiomOk ax := by
  have h : forbidden.all (fun ax => !elAxiom ax) = true := by decide +kernel
  intro ax mem good
  have bad := List.all_eq_true.mp h ax mem
  simp [(elAxiom_iff _).mpr good] at bad

theorem membership_only (x y : Axiom) :
    [x, y, x].all elAxiom = [y, x].all elAxiom := by
  have same (a : Axiom) : a ∈ [x,y,x] ↔ a ∈ [y,x] := by simp; grind
  apply Bool.eq_iff_iff.mpr
  simp only [elAxiomSet_iff, AxiomSet, same]

#print axioms empty_key
#print axioms written_arity
#print axioms inverse_in_chain
#print axioms accepted
#print axioms rejected
#print axioms membership_only

end L4Factoidal.OWL.Profiles.EL.Tests
