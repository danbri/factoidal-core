/-
OWL 2 Structural Specification §11.2, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

Controls for the property hierarchy restriction on the supplied axioms.
Simple roles, declarations, operand counts and imports are independent.
-/
import L4Factoidal.OWL.RoleHierarchy

namespace L4Factoidal.OWL.RoleHierarchy.Tests
open Struct Struct.Structural Struct.DL L4Factoidal.RDF

local instance : DecidableEq ObjPropExpr := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

private def father := ObjPropExpr.prop ⟨"urn:a:hasFather", rfl⟩
private def brother := ObjPropExpr.prop ⟨"urn:a:hasBrother", rfl⟩
private def uncle := ObjPropExpr.prop ⟨"urn:a:hasUncle", rfl⟩
private def wife := ObjPropExpr.prop ⟨"urn:a:hasWife", rfl⟩
private def aunt := ObjPropExpr.prop ⟨"urn:a:hasAuntInLaw", rfl⟩
private def child := ObjPropExpr.prop ⟨"urn:a:hasChild", rfl⟩
private def sibling := ObjPropExpr.prop ⟨"urn:a:hasSibling", rfl⟩
private def top := ObjPropExpr.prop DS.topObject

private def chain (ps : List ObjPropExpr) (q : ObjPropExpr) : Axiom :=
  .subObjectPropertyOf [] (.chain ps) q

private def sub (p q : ObjPropExpr) : Axiom := .subObjectPropertyOf [] (.single p) q

private def regular (xs : List Axiom) := check { axioms := xs }
private def requires (xs : List Axiom) (p q : ObjPropExpr) :=
  (forced { axioms := xs } p).contains q

/-! ## The three worked examples of §11.2 -/

private def first := chain [father, brother] uncle
private def second := chain [uncle, wife] aunt
private def cyclic := chain [child, uncle] brother
private def recursive := chain [child, sibling] child

#guard regular [first, second]
#guard requires [first, second] father aunt
#guard !requires [first, second] aunt father
#guard !requires [first, second] brother wife
#guard !regular [first, cyclic]
#guard requires [first, cyclic] brother brother
#guard requires [first, cyclic] uncle uncle
#guard regular [recursive]
#guard requires [recursive] sibling child
#guard !requires [recursive] child child

/-! ## Ordered chains and exemptions -/

-- A simple inclusion contributes a hierarchy arrow without imposing
-- a strict comparison. The chain of length one fails a different rule.
#guard regular [sub father uncle, sub uncle father]
#guard !requires [sub father uncle] father uncle
#guard !requires [chain [father] uncle] father uncle
#guard regular [chain [child, child] child]
#guard !requires [chain [child, child] child] child child
#guard regular [chain [father, top, uncle] top]
#guard !requires [chain [father, top, uncle] top] father top
#guard !regular [chain [father, inv top, uncle] (inv top)]

-- Moving the same occurrence into the interior changes the answer.
-- Removing either recursive end cannot exempt a second occurrence.
#guard regular [chain [child, sibling, father] child]
#guard regular [chain [sibling, father, child] child]
#guard !regular [chain [sibling, child, father] child]
#guard !regular [chain [child, sibling, child] child]
#guard !regular [chain [child, child, sibling] child]
#guard !regular [chain [sibling, child, child] child]
#guard !regular [recursive, sub child sibling]

/-! ## Compatibility with the §11.1 hierarchy -/

-- No reverse chain is needed. A single arrow, a path of arrows or a
-- reverse path from the end of a transitive comparison suffices.
#guard regular [first, sub father uncle]
#guard !regular [first, sub uncle father]
#guard !regular [first, sub uncle child, sub child father]
#guard !regular [first, second, sub aunt father]
#guard !regular [first, .equivalentObjectProperties [] [uncle, child, father]]
#guard !regular [first, .inverseObjectProperties [] uncle brother]
#guard !regular [first, sub uncle (inv brother)]

/-! ## The named right operand in the first order condition -/

theorem named_right (o : Ontology) (p : ObjPropExpr) (i : WfIri) :
    .prop i ∈ forced o (inv p) ↔ .prop i ∈ forced o p := by
  rw [mem_forced, mem_forced]
  exact ⟨fun h => by simpa using h.invert_left, Forced.invert_left⟩

private def inverseTarget := chain [father, brother] (inv uncle)

#guard requires [first] (inv father) uncle
#guard !requires [first] father (inv uncle)
#guard requires [chain [inv father, brother] uncle] father uncle
#guard requires [inverseTarget] father (inv uncle)
#guard !requires [inverseTarget] (inv father) (inv uncle)
#guard regular [inverseTarget, sub (inv uncle) (inv father)]
#guard !regular [inverseTarget, sub (inv uncle) father]

-- A change of orientation can become justified only after several
-- edges. From that named intermediate, a raw suffix may end at an
-- inverse expression, but a suffix needing another flip cannot.
private def toNamed := [inverseTarget, second]
private def raw := chain [aunt, sibling] (inv child)
private def flipped := chain [inv aunt, sibling] (inv child)

#guard requires toNamed (inv father) aunt
#guard !requires toNamed (inv father) (inv uncle)
#guard requires (raw :: toNamed) (inv father) (inv child)
#guard !requires (flipped :: toNamed) (inv father) (inv child)
#guard !regular (sub (inv child) (inv father) :: raw :: toNamed)
#guard regular (sub (inv child) (inv father) :: flipped :: toNamed)

-- The hierarchy arrows of a symmetric property connect both
-- orientations. Without that axiom the one-way comparison is safe.
private def opposite := chain [uncle, brother] (inv uncle)
#guard regular [opposite]
#guard !regular [opposite, .objectPropertyCharacteristic [] .symmetric uncle]
#guard !regular [chain [inv uncle, brother] uncle]

theorem cycle (o : Ontology) (p : ObjPropExpr) (hit : p ∈ forced o p) : check o = false := by
  rw [Bool.eq_false_iff, ne_eq, check_iff]
  exact ((mem_forced ..).mp hit).no_cycle

theorem presentation (o : Ontology) :
    check { o with axioms := o.axioms.reverse ++ o.axioms } = check o := by
  apply check_congr
  simp [ontologyId, Ontology.written]

#print axioms named_right
#print axioms cycle
#print axioms presentation
end L4Factoidal.OWL.RoleHierarchy.Tests
