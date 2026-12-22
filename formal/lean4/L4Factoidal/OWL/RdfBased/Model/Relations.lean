/-
Joint satisfaction of OWL 2 RDF-Based Semantics, Tables 5.4, 5.5,
5.8–5.10. Only rdf:nil has a sequence reading in this model. The
converse conditions for this reading have concrete witnesses.
-/
import L4Factoidal.OWL.RdfBased.Model.TableEdges

namespace L4Factoidal.OWL.RdfBased.Model
open L4Factoidal.RDF RL

set_option maxHeartbeats 1500000

theorem boolean : BooleanTables model where
  intersectionOf z s cs seq := by
    obtain ⟨rfl,rfl⟩ := only_nil seq
    change model.iext (prop 17) z nil ↔ _
    rw [prop_edge,full_link,full_class]
    simp [IC]
  unionOf z s cs seq := by
    obtain ⟨rfl,rfl⟩ := only_nil seq
    change model.iext (prop 16) z nil ↔ _
    rw [prop_edge,empty_link,empty_class]
    simp [IC]
  oneOf z s cs seq := by
    obtain ⟨rfl,rfl⟩ := only_nil seq
    change model.iext (prop 16) z nil ↔ _
    rw [prop_edge,empty_link,empty_class]
    simp [IC]
  datatypeIntersection _ _ _ seq ne := (ne (only_nil seq).2).elim
  datatypeUnion _ _ _ seq ne := (ne (only_nil seq).2).elim
  datatypeOneOf _ _ _ seq ne := (ne (only_nil seq).2).elim
  datatypeComplementOf _ _ hit := (no_link _ _ hit).elim
  complementOf := cc_pair 10 (by decide)
    (fun z c => ∀ x, icext model x z ↔ ¬ icext model x c)
    (by intro c d; simp only [classOf]; exact complement c d)

/-- Table 5.10 permits the same witness for all four links. Here
the universal class is a member of each marker class, and the
intersection link relates it to rdf:nil. -/
private theorem empty_sequence {kind link : WfIri} {P : List Node → Prop}
    (classEq : name kind = cls 4) (propEq : name link = prop 17) (ok : P []) :
    RelationTables.SequenceCondition model kind link P := by
  intro s xs seq
  obtain ⟨rfl,rfl⟩ := only_nil seq
  refine ⟨fun _ => ok,fun _ => ⟨cls 4,?_,?_⟩⟩
  · change icext model (cls 4) (name kind)
    rw [classEq,classOf]
    exact all_members _
  · change model.iext (name link) (cls 4) nil
    rw [propEq,prop_edge,full_link]
    exact ⟨rfl,rfl⟩

private theorem empty_classes : RelationTables.DisjointClasses model [] :=
  ⟨by simp,fun j => Fin.elim0 j⟩
private theorem empty_properties : RelationTables.DisjointProperties model [] :=
  ⟨by simp,fun j => Fin.elim0 j⟩

private theorem relation_prop (p : Pred) (x y : Node) :
    relation (prop p) x y ↔ edge p x y := prop_edge p x y

theorem relations : RelationTables model where
  subClassOf := cc_pair 4 (by decide)
    (fun c d => ∀ x, icext model x c → icext model x d)
    (by intro c d; simp only [classOf]; exact sub_class c d)
  subPropertyOf := pp_pair 3 (by decide)
    (fun p q => ∀ x y, model.iext p x y → model.iext q x y)
    (by intro p q; simp only [relation_prop]; exact sub_prop p q)
  domain := pc_pair 1 (by decide)
    (fun p c => ∀ x y, model.iext p x y → icext model x c)
    (by intro p c; simp only [relation_prop,classOf]; exact domain_iff p c)
  range := pc_pair 2 (by decide)
    (fun p c => ∀ x y, model.iext p x y → icext model y c)
    (by intro p c; simp only [relation_prop,classOf]; exact range_iff p c)
  sameAs x y := (prop_edge 11 x y).trans (same x y)
  differentFrom x y := (prop_edge 12 x y).trans (different x y)
  equivalentClass := cc_pair 6 (by decide)
    (fun c d => ∀ x, icext model x c ↔ icext model x d)
    (by intro c d; simp only [classOf]; exact eq_class c d)
  disjointWith := cc_pair 8 (by decide)
    (fun c d => ∀ x, icext model x c → icext model x d → False)
    (by intro c d; simp only [classOf]; exact disjoint_class c d)
  equivalentProperty := pp_pair 5 (by decide)
    (fun p q => ∀ x y, model.iext p x y ↔ model.iext q x y)
    (by intro p q; simp only [relation_prop]; exact eq_prop p q)
  propertyDisjointWith := pp_pair 7 (by decide)
    (fun p q => ∀ x y, model.iext p x y → model.iext q x y → False)
    (by intro p q; simp only [relation_prop]; exact disjoint_prop p q)
  disjointUnionOf z s cs seq := by
    obtain ⟨rfl,rfl⟩ := only_nil seq
    change model.iext (prop 16) z nil ↔ _
    rw [prop_edge,empty_link,empty_class]
    simp [IC]
    exact fun _ _ => empty_classes
  allDifferent := empty_sequence rfl rfl List.nodup_nil
  distinctMembers := empty_sequence rfl rfl List.nodup_nil
  allDisjointClasses := empty_sequence rfl rfl empty_classes
  allDisjointProperties := empty_sequence rfl rfl empty_properties

#print axioms boolean
#print axioms relations
end L4Factoidal.OWL.RdfBased.Model
