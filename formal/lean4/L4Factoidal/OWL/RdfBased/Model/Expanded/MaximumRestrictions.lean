/-
OWL 2 RDF-Based Semantics (2012), Table 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Both maximum predicates describe the universal class in this
interpretation. The only role selected by owl:onProperty is identity,
so every bound holds even when the class qualifier varies.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumNumbers
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.Existence
import L4Factoidal.OWL.RdfBased.MaximumLaws

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
open L4Factoidal.RDF Spec2004 RL JointDatatypes

variable (o : Options) (pair : XmlPair o) (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (lit : WfLiteral → U (family o pair)) (P : Plain → Prop)
local notation "D" => rdf o iri tags r
local notation "J" => interp (numbers o pair) lit

private theorem unique (x a b : U (family o pair))
    (l : (J).iext (prop 11) x a) (h : (J).iext (prop 11) x b) : a = b := by
  have id (y : U (family o pair)) : (J).iext (prop 11) x y ↔ x = y :=
    (prop_edge lit 11 x y).trans (Expanded.same x y)
  exact ((id a).mp l).symm.trans ((id b).mp h)

private theorem holds {z p : U (family o pair)} {n : Nat}
    (bound : extension (numbers o pair) (prop 17) z (realise o pair ((D).ref.nat n)))
    (onP : extension (numbers o pair) (prop 15) z p)
    (x : U (family o pair)) (Q : U (family o pair) → Prop)
    (sub : ∀ y, Q y → (J).iext p x y) :
    icext J x z ↔ RestrictionTables.Bound.maximum.holds n Q := by
  obtain ⟨rfl,rfl⟩ := (link (numbers o pair) z p).mp onP
  have bounds := ((maximum_iff o pair iri tags r _ n).mp bound).2
  have positive : 1 ≤ n := by omega
  exact iff_of_true ((Expanded.vocabulary lit false).classes.thing.2 x)
    (MaximumLaws.of_unique positive (unique o pair lit x) sub)

theorem restrictions (b : Basis D P J (realise o pair)) : RestrictionTables J b.numbers where
  someValues _ _ _ e _ := (no_link lit _ _ e).elim
  allValues _ _ _ e _ := (no_link lit _ _ e).elim
  hasValue _ _ _ e _ := (no_link lit _ _ e).elim
  hasSelf _ _ _ e _ := (no_link lit _ _ e).elim
  cardinality kind z n p e onP x := by
    cases kind with
    | minimum | exactly => exact (no_link lit _ _ e).elim
    | maximum =>
      exact holds o pair iri tags r lit (n := n) e onP x ((J).iext p x) (fun _ h => h)
  onClass kind z n p c e onP _ x := by
    cases kind with
    | minimum | exactly => exact (no_link lit _ _ e).elim
    | maximum =>
      exact holds o pair iri tags r lit (n := n) e onP x
        (fun y => (J).iext p x y ∧ icext J y c) (fun _ h => h.1)
  onData _ _ _ _ _ _ _ e := (no_link lit _ _ e).elim

#print axioms restrictions
end L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
