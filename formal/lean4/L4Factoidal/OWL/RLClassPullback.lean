/-
OWL 2 Profiles §4.3, Tables 6 and 7. A class expression and its
instances can have arbitrary denotations. Mapping a LIST witness
preserves every position, even when two elements have the same image.
-/
import L4Factoidal.OWL.RLPullback

namespace L4Factoidal.OWL.RL.FO.Pullback
open L4Factoidal.RDF Spec2004

variable {A D : Type} {d : RdfBased.Rdf2004.Specification A} {m : Model D}
  (c : Pullback d m)
include c

private theorem bound (i : c.Index) {x : D} {p : WfIri} {l : Typed}
    (h : m.T x (m.iri p) (m.typed l)) :
    (c.target i).T (c.f i x) ((c.target i).iri p) ((c.target i).typed l) := by
  simpa only [c.iri, c.typed] using c.mapT i h

/-- Table 6. A false head needs just one target. A triple head
must hold in every target, including owl:sameAs conclusions. -/
theorem classes : Classes m where
  clsThing := c.atom.mpr fun i => by
    simpa only [c.iri] using (c.rules i).classes.clsThing
  clsNothing1 := c.atom.mpr fun i => by
    simpa only [c.iri] using (c.rules i).classes.clsNothing1
  clsNothing2 empty :=
    (c.rules c.point).classes.clsNothing2 (c.namedAt c.point empty)
  clsInt1 op seq all := c.fixed.mpr fun i => by
    apply (c.rules i).classes.clsInt1 (c.edgeAt i op) (c.mapList i seq)
    intro k mem
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
    exact c.edgeAt i (all a ha)
  clsInt2 op seq inst k mem := c.fixed.mpr fun i =>
    (c.rules i).classes.clsInt2 (c.edgeAt i op) (c.mapList i seq)
      (c.edgeAt i inst) (c.f i k) (List.mem_map_of_mem mem)
  clsUni op seq mem inst := c.fixed.mpr fun i =>
    (c.rules i).classes.clsUni (c.edgeAt i op) (c.mapList i seq)
      (List.mem_map_of_mem mem) (c.edgeAt i inst)
  clsCom op left right :=
    let i := c.point
    (c.rules i).classes.clsCom (c.edgeAt i op) (c.edgeAt i left) (c.edgeAt i right)
  clsSvf1 someValues role edge inst := c.fixed.mpr fun i =>
    (c.rules i).classes.clsSvf1 (c.edgeAt i someValues) (c.edgeAt i role)
      (c.mapT i edge) (c.edgeAt i inst)
  clsSvf2 someValues role edge := c.fixed.mpr fun i =>
    (c.rules i).classes.clsSvf2 (c.namedAt i someValues) (c.edgeAt i role) (c.mapT i edge)
  clsAvf allValues role inst edge := c.fixed.mpr fun i =>
    (c.rules i).classes.clsAvf (c.edgeAt i allValues) (c.edgeAt i role)
      (c.edgeAt i inst) (c.mapT i edge)
  clsHv1 value role inst := c.atom.mpr fun i =>
    (c.rules i).classes.clsHv1 (c.edgeAt i value) (c.edgeAt i role) (c.edgeAt i inst)
  clsHv2 value role edge := c.fixed.mpr fun i =>
    (c.rules i).classes.clsHv2 (c.edgeAt i value) (c.edgeAt i role) (c.mapT i edge)
  clsMaxc1 zero role inst edge :=
    let i := c.point
    (c.rules i).classes.clsMaxc1 (c.bound i zero) (c.edgeAt i role)
      (c.edgeAt i inst) (c.mapT i edge)
  clsMaxc2 one role inst left right := c.fixed.mpr fun i =>
    (c.rules i).classes.clsMaxc2 (c.bound i one) (c.edgeAt i role)
      (c.edgeAt i inst) (c.mapT i left) (c.mapT i right)
  clsMaxqc1 zero role qual inst edge member :=
    let i := c.point
    (c.rules i).classes.clsMaxqc1 (c.bound i zero) (c.edgeAt i role) (c.edgeAt i qual)
      (c.edgeAt i inst) (c.mapT i edge) (c.edgeAt i member)
  clsMaxqc2 zero role thing inst edge :=
    let i := c.point
    (c.rules i).classes.clsMaxqc2 (c.bound i zero) (c.edgeAt i role) (c.namedAt i thing)
      (c.edgeAt i inst) (c.mapT i edge)
  clsMaxqc3 one role qual inst left first right second := c.fixed.mpr fun i =>
    (c.rules i).classes.clsMaxqc3 (c.bound i one) (c.edgeAt i role) (c.edgeAt i qual)
      (c.edgeAt i inst) (c.mapT i left) (c.edgeAt i first) (c.mapT i right) (c.edgeAt i second)
  clsMaxqc4 one role thing inst left right := c.fixed.mpr fun i =>
    (c.rules i).classes.clsMaxqc4 (c.bound i one) (c.edgeAt i role) (c.namedAt i thing)
      (c.edgeAt i inst) (c.mapT i left) (c.mapT i right)
  clsOo op seq y mem := c.fixed.mpr fun i =>
    (c.rules i).classes.clsOo (c.edgeAt i op) (c.mapList i seq)
      (c.f i y) (List.mem_map_of_mem mem)

/-- Table 7. For cax-adc, the two positions survive the map without
requiring distinct class denotations in the target. -/
theorem classAxioms : ClassAxioms m where
  caxSco sub inst := c.fixed.mpr fun i =>
    (c.rules i).classAxioms.caxSco (c.edgeAt i sub) (c.edgeAt i inst)
  caxEqc1 eq inst := c.fixed.mpr fun i =>
    (c.rules i).classAxioms.caxEqc1 (c.edgeAt i eq) (c.edgeAt i inst)
  caxEqc2 eq inst := c.fixed.mpr fun i =>
    (c.rules i).classAxioms.caxEqc2 (c.edgeAt i eq) (c.edgeAt i inst)
  caxDw op left right :=
    let i := c.point
    (c.rules i).classAxioms.caxDw (c.edgeAt i op) (c.edgeAt i left) (c.edgeAt i right)
  caxAdc tag members seq pair left right :=
    let i := c.point
    (c.rules i).classAxioms.caxAdc (c.namedAt i tag) (c.edgeAt i members) (c.mapList i seq)
      (pair.map (c.f i)) (c.edgeAt i left) (c.edgeAt i right)

#print axioms classes
#print axioms classAxioms
end L4Factoidal.OWL.RL.FO.Pullback
