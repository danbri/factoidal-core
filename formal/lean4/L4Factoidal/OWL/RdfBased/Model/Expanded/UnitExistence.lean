/-
OWL 2 RDF-Based Semantics (2012), Table 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Every individual has exactly one identity successor. The bound
attached to the class with the onProperty link has value one.
No other class supplies both antecedent edges of a restriction.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumExistence
import L4Factoidal.OWL.RdfBased.IdentityBounds

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
open L4Factoidal.RDF Spec2004 RL JointDatatypes RestrictionTables

variable (o : Options) (pair : XmlPair o) (paired : Bool)
    (iri : WfIri → Prop) (tags : String → Prop) (r : Reading)
    (lit : WfLiteral → U (family o pair)) {P : Plain → Prop}

local notation "D" => rdf o iri tags r
local notation "N" => unitNumbers o pair paired
local notation "J" => interp N lit

private theorem singleton (x : U (family o pair)) (k : Bound) :
    k.holds 1 ((J).iext (prop 11) x) := by
  have id (y : U (family o pair)) : (J).iext (prop 11) x y ↔ x = y :=
    (prop_edge lit 11 x y).trans (Expanded.same x y)
  exact IdentityBounds.one id k

private theorem unitRestrictions (b : Basis D P J (realise o pair)) :
    RestrictionTables J b.numbers where
  someValues _ _ _ edge _ := (no_link lit _ _ edge).elim
  allValues _ _ _ edge _ := (no_link lit _ _ edge).elim
  hasValue _ _ _ edge _ := (no_link lit _ _ edge).elim
  hasSelf _ _ _ edge _ := (no_link lit _ _ edge).elim
  cardinality kind z k p edge link x := by
    obtain ⟨rfl,rfl⟩ := (MaximumRole.link N z p).mp link
    have marked : MaximumRole.extension N (prop 17) (cls 4) (b.numbers.value k) := by
      cases paired
      · cases kind with
        | minimum | maximum => exact (no_link lit _ _ edge).elim
        | exactly => exact edge
      · cases kind with
        | minimum | maximum => exact edge
        | exactly => exact (no_link lit _ _ edge).elim
    have value := (MaximumRole.unit_iff N rfl _).mp marked
    obtain rfl : k = 1 := b.numbers.distinct
      (value.trans (MaximumRole.realise_one o pair iri tags r).symm)
    exact iff_of_true ((Expanded.vocabulary lit false).classes.thing.2 x)
      (singleton o pair paired lit x kind)
  onClass _ _ _ _ _ _ _ edge := (no_link lit _ _ edge).elim
  onData _ _ _ _ _ _ _ edge := (no_link lit _ _ edge).elim

theorem unitInterpretation (b : Basis D P J (realise o pair)) (multiple : Bool) :
    Rdf2004.Interpretation D multiple (scope D P)
      (assignment (i := J) D (realise o pair)) (b.parameters multiple) (realise o pair) :=
  (carrier N lit b multiple (unitRestrictions o pair paired iri tags r lit b)).complete

#print axioms singleton
#print axioms unitRestrictions
#print axioms unitInterpretation
end L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
