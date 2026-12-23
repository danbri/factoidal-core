/-
OWL 2 RDF-Based Semantics, Tables 5.4, 5.5, 5.8–5.10.
All class comparisons quantify over arbitrary resources, including
the fresh datatype entities and their values. All property comparisons
include the facet properties.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.TableEdges
import L4Factoidal.OWL.RdfBased.Model.Expanded.Domain
import L4Factoidal.OWL.RdfBased.Model.Expanded.Shapes

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
open L4Factoidal.RDF RL
variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit

set_option maxHeartbeats 1500000

private theorem class_iff (x : U M) :
    typ x (name RDFS.rdfsClass) ↔ member 0 x := type_cls 0 x

theorem boolean : BooleanTables I where
  intersectionOf z s cs seq := by
    obtain ⟨rfl,rfl⟩ := only_nil lit seq
    change (I).iext (prop 17) z nil ↔ _
    rw [prop_edge,full_link,full_class]
    simp [class_iff,icext_iff]
  unionOf z s cs seq := by
    obtain ⟨rfl,rfl⟩ := only_nil lit seq
    change (I).iext (prop 16) z nil ↔ _
    rw [prop_edge,empty_at_nil,empty_class]
    simp [class_iff,icext_iff]
  oneOf z s cs seq := by
    obtain ⟨rfl,rfl⟩ := only_nil lit seq
    change (I).iext (prop 16) z nil ↔ _
    rw [prop_edge,empty_at_nil,empty_class]
    simp [class_iff,icext_iff]
  datatypeIntersection _ _ _ seq ne := (ne (only_nil lit seq).2).elim
  datatypeUnion _ _ _ seq ne := (ne (only_nil lit seq).2).elim
  datatypeOneOf _ _ _ seq ne := (ne (only_nil lit seq).2).elim
  datatypeComplementOf _ _ hit := (no_link lit _ _ hit).elim
  complementOf x y := by
    change (I).iext (prop 10) x y ↔ _
    rw [prop_edge,ordinary (by decide),← complC_iff]
    simp only [complC,class_iff,icext_iff]

/-- Table 5.10 permits the same witness for all four links. Here
the universal class is a member of each marker class, and the
intersection link relates it to rdf:nil. -/
private theorem empty_sequence {kind link : WfIri} {P : List (U M) → Prop}
    (classEq : name (M := M) kind = cls 4) (propEq : name (M := M) link = prop 17) (ok : P []) :
    RelationTables.SequenceCondition I kind link P := by
  intro s xs seq
  obtain ⟨rfl,rfl⟩ := only_nil lit seq
  refine ⟨fun _ => ok,fun _ => ⟨cls 4,?_,?_⟩⟩
  · change icext I (cls 4) (name kind)
    rw [classEq,classOf]
    exact all_members _
  · change (I).iext (name link) (cls 4) nil
    rw [propEq,prop_edge,full_link]
    exact ⟨rfl,rfl⟩

private theorem empty_classes : RelationTables.DisjointClasses I [] :=
  ⟨by simp,fun j => Fin.elim0 j⟩
private theorem empty_properties : RelationTables.DisjointProperties I [] :=
  ⟨by simp,fun j => Fin.elim0 j⟩

private theorem relation_iff (q : Property) (x y : U M) :
    relation (property q) x y ↔ rel q x y := property_edge (fun _ => nil) q x y

theorem relations : RelationTables I where
  subClassOf x y := by
    change (I).iext (prop 4) x y ↔ _
    rw [prop_edge,subC_edge]
    simp only [subC,class_iff,icext_iff]
  equivalentClass x y := by
    change (I).iext (prop 6) x y ↔ _
    rw [prop_edge,eqC_edge]
    simp only [eqC,class_iff,icext_iff]
  disjointWith x y := by
    change (I).iext (prop 8) x y ↔ _
    rw [prop_edge,disC_edge]
    simp only [disC,class_iff,icext_iff]
  subPropertyOf := pp_pair lit 3 (by decide)
    (fun p q => ∀ x y, (I).iext p x y → (I).iext q x y)
    (by intro p q; simp only [relation_iff]; exact sub_prop p q)
  domain := pc_pair lit 1 (by decide)
    (fun p c => ∀ x y, (I).iext p x y → icext I x c)
    (by intro p c h; simp only [relation_iff,icext_iff]; exact domain_iff p c h)
  range := pc_pair lit 2 (by decide)
    (fun p c => ∀ x y, (I).iext p x y → icext I y c)
    (by intro p c h; simp only [relation_iff,icext_iff]; exact range_iff p c h)
  sameAs x y := (prop_edge lit 11 x y).trans (same x y)
  differentFrom x y := (prop_edge lit 12 x y).trans (different x y)
  equivalentProperty := pp_pair lit 5 (by decide)
    (fun p q => ∀ x y, (I).iext p x y ↔ (I).iext q x y)
    (by intro p q; simp only [relation_iff]; exact eq_prop p q)
  propertyDisjointWith := pp_pair lit 7 (by decide)
    (fun p q => ∀ x y, (I).iext p x y → (I).iext q x y → False)
    (by intro p q; simp only [relation_iff]; exact disjoint_prop p q)
  disjointUnionOf z s cs seq := by
    obtain ⟨rfl,rfl⟩ := only_nil lit seq
    change (I).iext (prop 16) z nil ↔ _
    rw [prop_edge,empty_at_nil,empty_class]
    simp [class_iff,icext_iff]
    exact fun _ _ => empty_classes lit
  allDifferent := empty_sequence lit rfl rfl List.nodup_nil
  distinctMembers := empty_sequence lit rfl rfl List.nodup_nil
  allDisjointClasses := empty_sequence lit rfl rfl (empty_classes lit)
  allDisjointProperties := empty_sequence lit rfl rfl (empty_properties lit)

#print axioms boolean
#print axioms relations
end L4Factoidal.OWL.RdfBased.Model.Expanded
