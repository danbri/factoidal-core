/-
OWL 2 Structural Specification §2.1 and Direct Semantics Tables 4–5.
A projected logical expression can have an unambiguous interpretation
even if too few structural operands remain in an unordered association.
The examples concern the projected expressions. They make no claim
that the RDF-to-OWL mapping accepts the original graphs in full.
-/
import L4Factoidal.OWL.ArityCheck
import L4Factoidal.OWL.DirectBooleanClasses

namespace L4Factoidal.OWL.ArityExamples
open Struct Struct.Structural L4Factoidal.RDF

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    (I : DS.Interpretation v Obj Data)

/-- The conclusion of WebOnt-I5.26-009 relates the same restriction
node to itself. The problem persists for every choice of restriction. -/
theorem self_equivalence (c : ClassExpr) :
    ¬ Arity.axiom (.equivalentClasses [] [c,c]) ∧
    I.holds (.equivalentClasses [] [c,c]) := by
  constructor
  · change ¬ (True ∧ Arity.classGroup (images classId [c,c]))
    simp [Arity.classGroup_images]
  · intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha hb
    rw [ha,hb]
    exact fun _ => Iff.rfl

/-- Six intersections in the WebOnt-description-logic-206 premise
have the same named class in both list positions. Inside a larger
axiom, the failure of the inner association is still observable. -/
theorem repeated_intersection (a c : ClassExpr) :
    ¬ Arity.axiom (.equivalentClasses [] [a,.intersection [c,c]]) ∧
    I.expr (.intersection [c,c]) = I.expr c := by
  constructor
  · intro ok
    have group : Arity.classGroup (images classId [a,.intersection [c,c]]) := ok.2
    have inner := (Arity.classGroup_images _).mp group |>.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have two : Arity.Two (images classId [c,c]) :=
      ((Arity.expr_iff (.intersection [c,c])).mp inner).1
    simp [Arity.two_images_iff] at two
  · funext x
    apply propext
    simp [DS.Interpretation.expr]

private def p : WfIri := ⟨"http://www.w3.org/2002/03owlt/I5.26/premises009#p",rfl⟩
private def restriction := ClassExpr.minCard 1 (.prop p) none
private def top := ClassExpr.cls ⟨"http://oiled.man.example.net/test#TOP",rfl⟩
private def c40 := ClassExpr.cls ⟨"http://oiled.man.example.net/test#C40",rfl⟩

#guard !ArityCheck.check { axioms := [.declaration [] .objectProperty p,
  .equivalentClasses [] [restriction,restriction]] }
#guard !ArityCheck.check { axioms := [.equivalentClasses [] [c40,.intersection [top,top]]] }
#guard ArityCheck.check { axioms := [.equivalentClasses [] [c40,top]] }

#print axioms self_equivalence
#print axioms repeated_intersection
end L4Factoidal.OWL.ArityExamples
