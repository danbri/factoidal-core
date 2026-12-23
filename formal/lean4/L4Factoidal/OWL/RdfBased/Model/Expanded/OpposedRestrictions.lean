/-
OWL 2 RDF-Based Semantics (2012), Table 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A property with no pairs has no existential witnesses. Every universal
restriction on it holds, even one whose filler has empty extension.
Both restriction resources in this interpretation use that property.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedNumbers
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedLinks
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedBasis
import L4Factoidal.OWL.RdfBased.Model.Expanded.TableEdges

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
open L4Factoidal.RDF Spec2004 RL JointDatatypes RestrictionTables

variable (o : Options) (pair : XmlPair o) (iri : WfIri → Prop) (tags : String → Prop)
    (r : Reading) (lit : WfLiteral → U (family o pair)) {P : Plain → Prop}
local notation "D" => rdf o iri tags r
local notation "N" => numbers o pair
local notation "J" => interp N lit

private theorem no_successors (x : U (family o pair)) (k : Nat) (hk : k ≠ 0) :
    ¬ Direct.AtLeast k ((J).iext (prop 24) x) := by
  rintro ⟨f,_,hit⟩
  exact no_link lit _ _ (hit ⟨0,Nat.pos_of_ne_zero hk⟩)

/-- Verification.
Says: the existential, universal and numerical edges satisfy every
mandatory restriction condition, for the actual datatype assignment.
Does not say: the two restriction resources must always denote these classes. -/
theorem restrictions (b : Basis D P J (realise o pair)) : RestrictionTables J b.numbers := by
  have full (x : U (family o pair)) : icext J x (cls 4) :=
    (membership N lit x (cls 4) (by decide : cc 4 ≠ 35)).mpr (ClassList.universal lit x)
  have empty (x : U (family o pair)) : ¬ icext J x (cls 5) :=
    fun h => (Expanded.vocabulary lit false).classes.nothing.2 x (old_type N lit h)
  refine ⟨?_,?_,fun _ _ _ e => (no_link lit _ _ e).elim,
    fun _ _ _ e => (no_link lit _ _ e).elim,?_,?_,?_⟩
  · intro z c p someEdge onP x
    obtain ⟨hz,rfl⟩ := (link N z p).mp onP
    have eq : z = cls 5 := by
      rcases (someLink N z c).mp someEdge with h | ⟨rfl,_⟩
      · exact h.1
      · rcases hz with h|h <;> cases h
    rw [eq]
    exact iff_of_false (empty x) (fun ⟨_,h,_⟩ => no_link lit _ _ h)
  · intro z c p allEdge onP x
    obtain ⟨hz,rfl⟩ := (link N z p).mp onP
    have eq : z = cls 4 := by
      rcases (allLink N z c).mp allEdge with h | ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact h.1
      all_goals rcases hz with h|h <;> cases h
    rw [eq]
    exact iff_of_true (full x) (fun _ h => (no_link lit _ _ h).elim)
  · intro k z count p bound onP x
    obtain ⟨_,rfl⟩ := (link N z p).mp onP
    cases k with
    | minimum =>
      obtain ⟨rfl,ne⟩ := (selected o pair iri tags r true z count).mp bound
      exact iff_of_false (empty x) (no_successors o pair lit x count (ne rfl))
    | maximum =>
      obtain ⟨rfl,_⟩ := (selected o pair iri tags r false z count).mp bound
      exact iff_of_true (full x) (no_successors o pair lit x (count+1) (Nat.succ_ne_zero _))
    | exactly => exact (no_link lit _ _ bound).elim
  · intro k _ _ _ _ e
    cases k <;> exact (no_link lit _ _ e).elim
  · intro k _ _ _ _ e
    cases k <;> exact (no_link lit _ _ e).elim

#print axioms no_successors
#print axioms restrictions
end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
