/-
OWL 2 RDF-Based Semantics (Second Edition), Tables 5.6, 5.8,
5.12 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Consequences of the semantic conditions in an arbitrary interpretation.
The choice below ranges over IR, including unnamed resources. It does
not add a witness function to an OWL interpretation or require that
different restrictions have different witnesses.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.RdfBased.ModalWitness
open L4Factoidal.RDF RL

/-- Choose a q-successor inside c for a positive witness, or outside c
for a counterexample. The fallback x makes the function total and gives
no evidence for an edge. -/
noncomputable def successor (i : RDF.Interp) (x q c : i.idom) (positive : Bool) : i.idom := by
  classical
  exact if found : ∃ y, i.iext q x y ∧ (icext i y c ↔ positive = true)
    then Classical.choose found else x

theorem successor_spec {i : RDF.Interp} {x q c : i.idom} {positive : Bool}
    (found : ∃ y, i.iext q x y ∧ (icext i y c ↔ positive = true)) :
    i.iext q x (successor i x q c positive) ∧
      (icext i (successor i x q c positive) c ↔ positive = true) := by
  rw [successor,dif_pos found]
  exact Classical.choose_spec found

theorem successor_default {i : RDF.Interp} {x q c : i.idom} {positive : Bool}
    (absent : ¬ ∃ y, i.iext q x y ∧ (icext i y c ↔ positive = true)) :
    successor i x q c positive = x := by
  rw [successor,dif_neg absent]

variable {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
include h

/-- Table 5.6, existential restriction. Every member has an edge
to a member of the filler class. -/
theorem some_edge {r q c x : i.idom}
    (onP : i.iext (i.iIri owlOnProperty) r q)
    (filler : i.iext (i.iIri owlSomeValuesFrom) r c)
    (mem : icext i x r) :
    i.iext q x (successor i x q c true) ∧ icext i (successor i x q c true) c := by
  obtain ⟨y,edge,hit⟩ := (h.restrictions.someValues r c q filler onP x).mp mem
  have found : ∃ z, i.iext q x z ∧ (icext i z c ↔ true = true) :=
    ⟨y,edge,iff_of_true hit rfl⟩
  exact ⟨(successor_spec found).1,(successor_spec found).2.mpr rfl⟩

/-- Table 5.6, universal restriction. Failure requires an actual
counterexample, since the restriction holds vacuously without edges. -/
theorem not_all_edge {r q c x : i.idom}
    (onP : i.iext (i.iIri owlOnProperty) r q)
    (filler : i.iext (i.iIri owlAllValuesFrom) r c)
    (mem : ¬ icext i x r) :
    i.iext q x (successor i x q c false) ∧ ¬ icext i (successor i x q c false) c := by
  have found : ∃ y, i.iext q x y ∧ (icext i y c ↔ false = true) := by
    apply Classical.byContradiction
    intro absent
    apply mem
    apply (h.restrictions.allValues r c q filler onP x).mpr
    intro y edge
    exact Classical.byContradiction fun miss =>
      absent ⟨y,edge,iff_of_false miss Bool.false_ne_true⟩
  exact ⟨(successor_spec found).1,fun hit => Bool.false_ne_true ((successor_spec found).2.mp hit)⟩

/-- Any qualifying target witnesses the existential condition. -/
theorem edge_some {r q c x y : i.idom}
    (onP : i.iext (i.iIri owlOnProperty) r q)
    (filler : i.iext (i.iIri owlSomeValuesFrom) r c)
    (edge : i.iext q x y) : icext i y c → icext i x r :=
  fun hit => (h.restrictions.someValues r c q filler onP x).mpr ⟨y,edge,hit⟩

/-- The universal condition applies to every target of the property. -/
theorem edge_all {r q c x y : i.idom}
    (onP : i.iext (i.iIri owlOnProperty) r q)
    (filler : i.iext (i.iIri owlAllValuesFrom) r c)
    (edge : i.iext q x y) : icext i x r → icext i y c :=
  fun mem => (h.restrictions.allValues r c q filler onP x).mp mem y edge

/-- Table 5.12 turns a universal restriction on the inverse into a
condition on each predecessor of a member. -/
theorem inverse_all {r q c u x y : i.idom}
    (onP : i.iext (i.iIri owlOnProperty) r q)
    (filler : i.iext (i.iIri owlAllValuesFrom) r c)
    (inv : i.iext (i.iIri owlInverseOf) q u)
    (edge : i.iext u x y) : icext i y r → icext i x c :=
  edge_all h onP filler (((h.properties.inverse q u).mp inv).2.2 y x |>.mpr edge)

private theorem lift_edge {q f x y : i.idom}
    (sub : q = f ∨ i.iext (i.iIri rdfsSubPropertyOf) q f)
    (edge : i.iext q x y) : i.iext f x y := by
  rcases sub with rfl | sub
  · exact edge
  · exact ((h.relations.subPropertyOf q f).mp sub).2.2 x y edge

/-- Tables 5.8 and 5.13. Two edges from the same source agree on
their target when each uses a functional property or one of its
subproperties. The properties themselves may be distinct. -/
theorem common_target {f q u x y z : i.idom}
    (functional : icext i f (i.iIri owlFunctionalProperty))
    (left : q = f ∨ i.iext (i.iIri rdfsSubPropertyOf) q f)
    (right : u = f ∨ i.iext (i.iIri rdfsSubPropertyOf) u f)
    (edge₁ : i.iext q x y) (edge₂ : i.iext u x z) : y = z :=
  ((h.properties.functional f).mp functional).2 x y z
    (lift_edge h left edge₁) (lift_edge h right edge₂)

/-- Two existential restrictions under a common functional property
require a single resource in both filler classes. This implication
does not require either filler class to have a named member. -/
theorem shared_targets {f q u r s c d x : i.idom}
    (functional : icext i f (i.iIri owlFunctionalProperty))
    (left : q = f ∨ i.iext (i.iIri rdfsSubPropertyOf) q f)
    (right : u = f ∨ i.iext (i.iIri rdfsSubPropertyOf) u f)
    (onQ : i.iext (i.iIri owlOnProperty) r q)
    (someC : i.iext (i.iIri owlSomeValuesFrom) r c)
    (onU : i.iext (i.iIri owlOnProperty) s u)
    (someD : i.iext (i.iIri owlSomeValuesFrom) s d)
    (inR : icext i x r) (inS : icext i x s) :
    ∃ y, i.iext q x y ∧ i.iext u x y ∧ icext i y c ∧ icext i y d := by
  obtain ⟨edge₁,hit₁⟩ := some_edge h onQ someC inR
  obtain ⟨edge₂,hit₂⟩ := some_edge h onU someD inS
  have eq := common_target h functional left right edge₁ edge₂
  rw [← eq] at edge₂ hit₂
  exact ⟨_,edge₁,edge₂,hit₁,hit₂⟩

#print axioms successor
#print axioms successor_spec
#print axioms successor_default
#print axioms some_edge
#print axioms not_all_edge
#print axioms edge_some
#print axioms edge_all
#print axioms inverse_all
#print axioms common_target
#print axioms shared_targets
end L4Factoidal.OWL.RdfBased.ModalWitness
