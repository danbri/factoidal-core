/-
OWL 2 RDF-Based Semantics (Second Edition), §§4 and 5, Table 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A model for a qualified maximum on the universal property. Its
qualifying class has just one member. The unqualified maximum
predicate has empty extension. These choices are local to a model.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumExistence
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListEnumeration

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.QualifiedRole
open L4Factoidal.RDF Spec2004 RL JointDatatypes
open MaximumRole (interp)

variable (o : Options) (pair : XmlPair o)

noncomputable def numbers : MaximumRole.Numbers (family o pair) :=
  { MaximumRole.numbers o pair with layout := .qualified }

variable (iri : WfIri → Prop) (tags : String → Prop) (r : Reading)
    (lit : WfLiteral → U (family o pair)) {P : Plain → Prop}
local notation "D" => rdf o iri tags r
local notation "N" => numbers o pair
local notation "J" => interp N lit

/-- Invariant.
Says: the selected qualified bounds denote the natural numbers one and two.
Does not say: other OWL bounds are invalid. -/
theorem upper_iff (z : U (family o pair)) (k : Nat) :
    MaximumRole.extension N (prop 17) z (realise o pair ((D).ref.nat k)) ↔
      z = cls 4 ∧ (k = 1 ∨ k = 2) :=
  (MaximumRole.two_values N _ _ (.inr rfl)).trans
    (and_congr_right fun _ => MaximumRole.selected_iff o pair iri tags r k)

/-- Bridge, OWL 2 RDF-Based Semantics Table 5.6.
Says: the singleton qualifier satisfies Table 5.6 for both positive bounds.
Does not say: the total number of successors is bounded. -/
theorem restrictions (b : Basis D P J (realise o pair)) : RestrictionTables J b.numbers where
  someValues _ _ _ edge _ := (no_link lit _ _ edge).elim
  allValues _ _ _ edge _ := (no_link lit _ _ edge).elim
  hasValue _ _ _ edge _ := (no_link lit _ _ edge).elim
  hasSelf _ _ _ edge _ := (no_link lit _ _ edge).elim
  cardinality kind _ _ _ edge _ := by cases kind <;> exact (no_link lit _ _ edge).elim
  onClass kind z k p c edge _ onC x := by
    cases kind with
    | minimum | exactly => exact (no_link lit _ _ edge).elim
    | maximum =>
      obtain ⟨rfl,rfl⟩ := (MaximumRole.qualifier N z c).mp onC
      have limit := ((upper_iff o pair iri tags r _ k).mp edge).2
      have positive : 1 ≤ k := by omega
      have unique : ∀ a b, icext J a (cls 8) → icext J b (cls 8) → a = b :=
        fun a b ha hb => ((ClassList.exactlyNil lit a).mp ha).trans
          ((ClassList.exactlyNil lit b).mp hb).symm
      exact iff_of_true ((Expanded.vocabulary lit false).classes.thing.2 x)
        (MaximumLaws.of_unique positive unique (fun _ h => h.2))
  onData _ _ _ _ _ _ _ edge := (no_link lit _ _ edge).elim

/-- Invariant.
Says: the proposed interpretation satisfies the table laws for either tuple option.
Does not say: every assignment of input names satisfies the premise. -/
theorem laws (b : Basis D P J (realise o pair)) (multiple : Bool) : b.Laws multiple where
  empty := MaximumRole.empty N lit
  vocabulary := MaximumRole.vocabulary N lit multiple
  boolean := MaximumRole.boolean N lit
  restrictions := restrictions o pair iri tags r lit b
  atNil := MaximumRole.atNil N lit
  relations := MaximumRole.relations N lit
  properties := MaximumRole.properties N lit

/-- Invariant.
Says: no resource in this interpretation represents the complement of the singleton.
Does not say: no interpretation can represent that complement. -/
theorem missing (x : U (family o pair)) : ¬ (J).iext ((J).iIri owlComplementOf) x (cls 8) := by
  intro edge
  have bound := MaximumRole.upper N (q := .inl 10) edge
  have absent : ∀ i : Point, ¬ Rel (MaximumRole.high .qualified 10) i (cc 8) := by
    unfold Rel
    decide +kernel
  exact absent _ bound

#print axioms upper_iff
#print axioms restrictions
#print axioms laws
#print axioms missing
end L4Factoidal.OWL.RdfBased.Model.Expanded.QualifiedRole
