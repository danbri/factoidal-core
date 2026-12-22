/-
OWL 2 RDF-Based Semantics, 11 December 2012, Tables 5.9, 5.10 and 5.15.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Consequences in the interpretation domain. In particular, a data value
here is the denotation of an object, independently of its spelling.
-/
import L4Factoidal.OWL.RdfBased.PropertyTables
import L4Factoidal.OWL.RdfBased.RelationTables

namespace L4Factoidal.OWL.RdfBased.DataClash
open L4Factoidal.RDF RL

variable {i : Interp}

/-- The three edges must use one witness. Table 5.15 imposes the
negative condition without a separate typing premise on the witness. -/
theorem negative (h : PropertyTables i) {z x p y : i.idom}
    {q : WfIri} (kind : q = owlTargetValue ∨ q = owlTargetIndividual)
    (source : i.iext (i.iIri owlSourceIndividual) z x)
    (property : i.iext (i.iIri owlAssertionProperty) z p)
    (target : i.iext (i.iIri q) z y) : ¬ i.iext p x y := by
  rcases kind with rfl | rfl
  · exact (h.negativeValue _ _ _ _ ⟨source, property, target⟩).2
  · exact h.negativeIndividual _ _ _ _ ⟨source, property, target⟩

/-- Table 5.9 disjoins pairs, allowing a common subject or a common
object separately. No unique-name assumption is involved. -/
theorem disjoint (h : RelationTables i) {p q x y : i.idom}
    (apart : i.iext (i.iIri owlPropertyDisjointWith) p q)
    (edge : i.iext p x y) : ¬ i.iext q x y :=
  ((h.propertyDisjointWith _ _).mp apart).2.2 _ _ edge

/-- For a common object, subjects at distinct positions in a Table
5.10 disjoint property sequence must be distinct. Repeating a property
in the sequence does not remove the condition on those positions. -/
theorem sources {ps xs : List i.idom} {y : i.idom}
    (apart : RelationTables.DisjointProperties i ps) (len : xs.length = ps.length)
    (edge : ∀ j : Fin xs.length, i.iext (ps.get (j.cast len)) (xs.get j) y) :
    xs.Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro j k hj hk lt eq
  have left := edge ⟨j,hj⟩
  rw [List.get_eq_getElem, List.get_eq_getElem, eq] at left
  exact apart.2 (Fin.cast len ⟨j,hj⟩) (Fin.cast len ⟨k,hk⟩)
    (fun same => Nat.ne_of_lt lt (congrArg Fin.val same)) _ _ left (edge ⟨k,hk⟩)

/-- The dual statement applies to a sequence of objects of a common
subject. Neither statement assumes a sequence head for the result. -/
theorem targets {ps ys : List i.idom} {x : i.idom}
    (apart : RelationTables.DisjointProperties i ps) (len : ys.length = ps.length)
    (edge : ∀ j : Fin ys.length, i.iext (ps.get (j.cast len)) x (ys.get j)) :
    ys.Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro j k hj hk lt eq
  have left := edge ⟨j,hj⟩
  rw [List.get_eq_getElem, List.get_eq_getElem, eq] at left
  exact apart.2 (Fin.cast len ⟨j,hj⟩) (Fin.cast len ⟨k,hk⟩)
    (fun same => Nat.ne_of_lt lt (congrArg Fin.val same)) _ _ left (edge ⟨k,hk⟩)

#print axioms negative
#print axioms disjoint
#print axioms sources
#print axioms targets
end L4Factoidal.OWL.RdfBased.DataClash
