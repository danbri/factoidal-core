/-
OWL 2 RDF-Based Semantics §4.1, Tables 5.3 and 5.6 (2012).
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

For a property with no pairs, every upper bound holds and every
strictly positive lower bound fails. The numeric predicates use
the same integer embedding as the RDF datatype assignment.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedNames
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumNumbers

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
open L4Factoidal.RDF Spec2004 RL JointDatatypes
open MaximumRole (natural natural_mem)

variable (o : Options) (pair : XmlPair o)

noncomputable def numbers : Numbers (family o pair) where
  zero := natural o 0
  zero_mem _ := natural_mem o 0
  pos := ⟨natural o 1,natural o 2,fun _ => natural_mem o 1,fun _ => natural_mem o 2,
    fun e => (by decide : (1 : Nat) ≠ 0) (DirectMap.nat_injective (numeric o) 1 0 e),
    fun e => (by decide : (2 : Nat) ≠ 0) (DirectMap.nat_injective (numeric o) 2 0 e),
    fun e => (by decide : (1 : Nat) ≠ 2) (DirectMap.nat_injective (numeric o) 1 2 e)⟩

variable (iri : WfIri → Prop) (tags : String → Prop) (r : Reading)
local notation "D" => rdf o iri tags r
local notation "N" => numbers o pair

/-- Characterisation.
Says: the witness selects strictly positive lower bounds and arbitrary
upper bounds. The source of each edge is fixed independently of the numeral.
Does not say: these are the only bounds allowed in other models. -/
theorem selected (positive : Bool) (z : U (family o pair)) (k : Nat) :
    boundEdge N positive z (realise o pair ((D).ref.nat k)) ↔
      z = cls (source positive) ∧ (positive = true → k ≠ 0) := by
  constructor
  · rintro ⟨hz,a,eq,_,ne⟩
    refine ⟨hz,fun hp hk => ne hp ?_⟩
    subst k
    exact U.value.inj (eq.symm.trans (value o pair (natural_mem o 0)))
  · rintro ⟨hz,ne⟩
    exact ⟨hz,natural o k,value o pair (natural_mem o k),fun _ => natural_mem o k,
      fun hp e => ne hp (DirectMap.nat_injective (numeric o) k 0 e)⟩

#print axioms selected
end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
