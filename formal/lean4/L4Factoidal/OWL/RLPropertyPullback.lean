/-
OWL 2 Profiles §4.3, Tables 5 and 9.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules

An atom holds in the pullback exactly when all its projections hold.
A contradiction requires just one projection. The witnesses of LIST,
property chains and keys are projected with the atoms they constrain.
-/
import L4Factoidal.OWL.RLPullback

namespace L4Factoidal.OWL.RL.FO.Pullback
open L4Factoidal.RDF

variable {A D : Type} {d : RdfBased.Rdf2004.Specification A} {m : Model D} (c : Pullback d m)
include c

/-- The same source tuple supplies a value for every projected key
position. Identifying two property names does not require choosing
new values or preserving the distinctions between the names. -/
theorem mapShared (i : c.Index) {x y : D} {ps : List D}
    (values : ∀ p ∈ ps, ∃ z, m.T x p z ∧ m.T y p z) :
    ∀ q ∈ ps.map (c.f i), ∃ v,
      (c.target i).T (c.f i x) q v ∧ (c.target i).T (c.f i y) q v := by
  intro q mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  obtain ⟨z,left,right⟩ := values p hp
  exact ⟨c.f i z,c.mapT i left,c.mapT i right⟩

/-- Table 5. The maps need be neither injective nor surjective. -/
theorem properties : Properties m where
  prpAp := fun builtin => c.fixed.mpr fun i => by
    simpa only [c.iri] using (c.rules i).properties.prpAp builtin
  prpDom := fun dom edge => c.fixed.mpr fun i =>
    (c.rules i).properties.prpDom (c.edgeAt i dom) (c.mapT i edge)
  prpRng := fun rng edge => c.fixed.mpr fun i =>
    (c.rules i).properties.prpRng (c.edgeAt i rng) (c.mapT i edge)
  prpFp := fun fp a b => c.fixed.mpr fun i =>
    (c.rules i).properties.prpFp (c.namedAt i fp) (c.mapT i a) (c.mapT i b)
  prpIfp := fun ifp a b => c.fixed.mpr fun i =>
    (c.rules i).properties.prpIfp (c.namedAt i ifp) (c.mapT i a) (c.mapT i b)
  prpIrp := fun irp edge =>
    (c.rules c.point).properties.prpIrp (c.namedAt c.point irp) (c.mapT c.point edge)
  prpSymp := fun sym edge => c.atom.mpr fun i =>
    (c.rules i).properties.prpSymp (c.namedAt i sym) (c.mapT i edge)
  prpAsyp := fun asym a b =>
    (c.rules c.point).properties.prpAsyp (c.namedAt c.point asym) (c.mapT c.point a) (c.mapT c.point b)
  prpTrp := fun trans a b => c.atom.mpr fun i =>
    (c.rules i).properties.prpTrp (c.namedAt i trans) (c.mapT i a) (c.mapT i b)
  prpSpo1 := fun sub edge => c.atom.mpr fun i =>
    (c.rules i).properties.prpSpo1 (c.edgeAt i sub) (c.mapT i edge)
  prpSpo2 := fun chain seq path => c.atom.mpr fun i =>
    (c.rules i).properties.prpSpo2 (c.edgeAt i chain) (c.mapList i seq) (c.mapPath i path)
  prpEqp1 := fun eq edge => c.atom.mpr fun i =>
    (c.rules i).properties.prpEqp1 (c.edgeAt i eq) (c.mapT i edge)
  prpEqp2 := fun eq edge => c.atom.mpr fun i =>
    (c.rules i).properties.prpEqp2 (c.edgeAt i eq) (c.mapT i edge)
  prpPdw := fun separate a b =>
    (c.rules c.point).properties.prpPdw (c.edgeAt c.point separate) (c.mapT c.point a) (c.mapT c.point b)
  prpAdp := fun group members seq positions a b =>
    (c.rules c.point).properties.prpAdp (c.namedAt c.point group) (c.edgeAt c.point members)
      (c.mapList c.point seq) (positions.map (c.f c.point)) (c.mapT c.point a) (c.mapT c.point b)
  prpInv1 := fun inv edge => c.atom.mpr fun i =>
    (c.rules i).properties.prpInv1 (c.edgeAt i inv) (c.mapT i edge)
  prpInv2 := fun inv edge => c.atom.mpr fun i =>
    (c.rules i).properties.prpInv2 (c.edgeAt i inv) (c.mapT i edge)
  prpKey := fun key seq left right values => c.fixed.mpr fun i =>
    (c.rules i).properties.prpKey (c.edgeAt i key) (c.mapList i seq) (c.edgeAt i left)
      (c.edgeAt i right) (c.mapShared i values)
  prpNpa1 := fun src prop tgt edge =>
    (c.rules c.point).properties.prpNpa1 (c.edgeAt c.point src) (c.edgeAt c.point prop)
      (c.edgeAt c.point tgt) (c.mapT c.point edge)
  prpNpa2 := fun src prop tgt edge =>
    (c.rules c.point).properties.prpNpa2 (c.edgeAt c.point src) (c.edgeAt c.point prop)
      (c.edgeAt c.point tgt) (c.mapT c.point edge)

/-- Table 9. The same intermediate node is used in each projection
of a rule instance, including both sides of a property restriction. -/
theorem schema : Schema m where
  scmCls := fun cls => by
    have h := fun i => (c.rules i).schema.scmCls (c.namedAt i cls)
    exact ⟨c.fixed.mpr fun i => (h i).1,
      c.fixed.mpr fun i => (h i).2.1,
      c.fixed.mpr fun i => by simpa only [c.iri] using (h i).2.2.1,
      c.fixed.mpr fun i => by simpa only [c.iri] using (h i).2.2.2⟩
  scmSco := fun a b => c.fixed.mpr fun i =>
    (c.rules i).schema.scmSco (c.edgeAt i a) (c.edgeAt i b)
  scmEqc1 := fun eq => by
    have h := fun i => (c.rules i).schema.scmEqc1 (c.edgeAt i eq)
    exact ⟨c.fixed.mpr fun i => (h i).1,c.fixed.mpr fun i => (h i).2⟩
  scmEqc2 := fun a b => c.fixed.mpr fun i =>
    (c.rules i).schema.scmEqc2 (c.edgeAt i a) (c.edgeAt i b)
  scmOp := fun op => by
    have h := fun i => (c.rules i).schema.scmOp (c.namedAt i op)
    exact ⟨c.fixed.mpr fun i => (h i).1,c.fixed.mpr fun i => (h i).2⟩
  scmDp := fun dp => by
    have h := fun i => (c.rules i).schema.scmDp (c.namedAt i dp)
    exact ⟨c.fixed.mpr fun i => (h i).1,c.fixed.mpr fun i => (h i).2⟩
  scmSpo := fun a b => c.fixed.mpr fun i =>
    (c.rules i).schema.scmSpo (c.edgeAt i a) (c.edgeAt i b)
  scmEqp1 := fun eq => by
    have h := fun i => (c.rules i).schema.scmEqp1 (c.edgeAt i eq)
    exact ⟨c.fixed.mpr fun i => (h i).1,c.fixed.mpr fun i => (h i).2⟩
  scmEqp2 := fun a b => c.fixed.mpr fun i =>
    (c.rules i).schema.scmEqp2 (c.edgeAt i a) (c.edgeAt i b)
  scmDom1 := fun dom sub => c.fixed.mpr fun i =>
    (c.rules i).schema.scmDom1 (c.edgeAt i dom) (c.edgeAt i sub)
  scmDom2 := fun dom sub => c.fixed.mpr fun i =>
    (c.rules i).schema.scmDom2 (c.edgeAt i dom) (c.edgeAt i sub)
  scmRng1 := fun rng sub => c.fixed.mpr fun i =>
    (c.rules i).schema.scmRng1 (c.edgeAt i rng) (c.edgeAt i sub)
  scmRng2 := fun rng sub => c.fixed.mpr fun i =>
    (c.rules i).schema.scmRng2 (c.edgeAt i rng) (c.edgeAt i sub)
  scmHv := fun v a w b sub => c.fixed.mpr fun i =>
    (c.rules i).schema.scmHv (c.edgeAt i v) (c.edgeAt i a) (c.edgeAt i w)
      (c.edgeAt i b) (c.edgeAt i sub)
  scmSvf1 := fun v a w b sub => c.fixed.mpr fun i =>
    (c.rules i).schema.scmSvf1 (c.edgeAt i v) (c.edgeAt i a) (c.edgeAt i w)
      (c.edgeAt i b) (c.edgeAt i sub)
  scmSvf2 := fun v a w b sub => c.fixed.mpr fun i =>
    (c.rules i).schema.scmSvf2 (c.edgeAt i v) (c.edgeAt i a) (c.edgeAt i w)
      (c.edgeAt i b) (c.edgeAt i sub)
  scmAvf1 := fun v a w b sub => c.fixed.mpr fun i =>
    (c.rules i).schema.scmAvf1 (c.edgeAt i v) (c.edgeAt i a) (c.edgeAt i w)
      (c.edgeAt i b) (c.edgeAt i sub)
  scmAvf2 := fun v a w b sub => c.fixed.mpr fun i =>
    (c.rules i).schema.scmAvf2 (c.edgeAt i v) (c.edgeAt i a) (c.edgeAt i w)
      (c.edgeAt i b) (c.edgeAt i sub)
  scmInt := fun meet seq _ mem => c.fixed.mpr fun i =>
    (c.rules i).schema.scmInt (c.edgeAt i meet) (c.mapList i seq) _ (List.mem_map_of_mem mem)
  scmUni := fun join seq _ mem => c.fixed.mpr fun i =>
    (c.rules i).schema.scmUni (c.edgeAt i join) (c.mapList i seq) _ (List.mem_map_of_mem mem)

#print axioms mapShared
#print axioms properties
#print axioms schema
end L4Factoidal.OWL.RL.FO.Pullback
