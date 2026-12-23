/-
OWL 2 RDF-Based Semantics (Second Edition), Tables 5.10, 5.11 and 5.14.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

In the collection interpretation, two cells represent a property
chain and its suffix. Their common entry denotes the universal
relation. These facts are specific to this interpretation.
-/
import L4Factoidal.OWL.RdfBased.UniversalPaths
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
import L4Factoidal.OWL.RdfBased.Model.Expanded.Shapes

namespace L4Factoidal.OWL.RdfBased.PropertyList
open L4Factoidal.RDF RL
open Model (Pred Rel top_iff)
open Model.Expanded
variable {M : Family} (lit : WfLiteral → U M) {ps : List (U M)}
local notation "J" => ClassList.interp lit

private theorem top (x y : U M) : (J).iext (prop 13) x y :=
  (prop_edge lit 13 x y).mpr ((ordinary (by decide) x y).mpr (top_iff _ _))

private theorem typed : icext J (prop 13) ((J).iIri RDFS.rdfProperty) :=
  (ip lit _).mpr ⟨.inl 13,rfl⟩

/-- In this sample only one property can have both of these edges.
The colour for a facet is also included in the test. -/
private theorem unique_mask : ∀ q : Pred,
    Rel (upperBound q) 0 0 → Rel (upperBound q) 0 1 → q = 13 := by
  unfold Rel
  decide +kernel

private theorem top_of_index {q : Model.Expanded.Property} (h : index q = 13) :
    property (M := M) q = prop 13 := by
  cases q with
  | inl k =>
    change k = 13 at h
    subst k
    rfl
  | inr _ => exact ((by decide : (14 : Pred) ≠ 13) h).elim

private theorem unique (p : U M) (full : ∀ x y, relation p x y) : p = prop 13 := by
  obtain ⟨q,eq,h⟩ := full (.base 0) (.base 0)
  obtain ⟨r,eq',h'⟩ := full (.base 0) (.base 1)
  have e := rel_upper h
  have e' := rel_upper h'
  rw [tag_base] at e
  rw [tag_base,tag_base,property_injective (eq'.symm.trans eq)] at e'
  exact eq.trans (top_of_index (unique_mask (index q) e e'))

/-- Table 5.11, interpretation witness.
Says: precisely the universal property contains this path in the model.
Does not say: every interpretation names a unique universal property. -/
theorem chain (p : U M) (rep : Repeats (prop 13) ps) :
    p = prop 13 ↔
      icext J p ((J).iIri RDFS.rdfProperty) ∧
      (∀ q ∈ ps, icext J q ((J).iIri RDFS.rdfProperty)) ∧
      ∀ x y, PropertyPath J ps x y → (J).iext p x y := by
  constructor
  · rintro rfl
    exact ⟨typed lit,rep.all.mpr (typed lit),fun x y _ => top lit x y⟩
  · rintro ⟨_,_,cover⟩
    have ne : ps ≠ [] := by
      rintro rfl
      exact List.not_mem_nil rep.member
    exact unique p (fun x y => cover x y (path (i := J) (rep.all.mpr (top lit)) ne x y))

/-- Table 5.14, interpretation witness.
Says: only the empty class and two singletons admit these keys here.
Does not say: other classes cannot have keys with different properties. -/
theorem key (c : U M) (rep : Repeats (prop 13) ps) :
    (c = cls 5 ∨ c = cls 7 ∨ c = cls 8) ↔
      icext J c ((J).iIri RDFS.rdfsClass) ∧
      (∀ q ∈ ps, icext J q ((J).iIri RDFS.rdfProperty)) ∧ KeyCondition J c ps := by
  rw [key_class, key_iff (i := J) (rep.all.mpr (top lit)),
    and_iff_right (rep.all.mpr (typed lit))]
  exact and_congr (classOf lit 0 c).symm (forall_congr' fun x => forall_congr' fun y =>
    imp_congr (icext_iff lit x c).symm (imp_congr (icext_iff lit y c).symm Iff.rfl))

/-- Table 5.10, interpretation witness.
Says: only the singleton list of universal properties is pairwise disjoint.
Does not say: a sequence of other properties cannot be pairwise disjoint. -/
theorem disjoint (rep : Repeats (prop 13) ps) :
    RelationTables.DisjointProperties J ps ↔ ps = [prop 13] :=
  disjoint_iff (i := J) rep (typed lit)
    ⟨Model.Expanded.nil,Model.Expanded.nil,top lit _ _⟩

#print axioms disjoint
#print axioms chain
#print axioms key
end L4Factoidal.OWL.RdfBased.PropertyList
