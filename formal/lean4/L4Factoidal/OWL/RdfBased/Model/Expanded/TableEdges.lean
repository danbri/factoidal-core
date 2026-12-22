/-
Connecting edge proofs on the expanded domain to the semantic tables.
This example interprets rdf:first and owl:onProperty by the empty
property. The proof is independent of the literal assignment.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Interpretation
import L4Factoidal.OWL.RdfBased.Model.Expanded.Subproperty
import L4Factoidal.OWL.RdfBased.Model.EmptySequences

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
open L4Factoidal.RDF RL
variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit

theorem no_link (x y : U M) : ¬ (I).iext (prop 24) x y := by
  rw [prop_edge,ordinary (by decide)]
  exact Model.empty _ _

theorem no_first : EmptySequences.Empty I := no_link lit

theorem only_nil {s : U M} {xs : List (U M)} (seq : SeqIs I s xs) : s = nil ∧ xs = [] :=
  EmptySequences.only_nil (no_first lit) seq

theorem restrictions (ns : NonnegativeValues I) : RestrictionTables I ns where
  someValues _ _ _ _ e := (no_link lit _ _ e).elim
  allValues _ _ _ _ e := (no_link lit _ _ e).elim
  hasValue _ _ _ _ e := (no_link lit _ _ e).elim
  hasSelf _ _ _ _ e := (no_link lit _ _ e).elim
  cardinality _ _ _ _ _ e := (no_link lit _ _ e).elim
  onClass _ _ _ _ _ _ e := (no_link lit _ _ e).elim
  onData _ _ _ _ _ _ e := (no_link lit _ _ e).elim

theorem atNil : EmptySequences.EmptyRestriction I :=
  fun _ _ e => (no_link lit _ _ e).elim

theorem pp_pair (p : Pred) (hp : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 9)
    (test : U M → U M → Prop)
    (law : ∀ q r, edge (M := M) p (property q) (property r) ↔ test (property q) (property r))
    (x y : U M) : (I).iext (prop p) x y ↔
      icext I x ((I).iIri RDFS.rdfProperty) ∧ icext I y ((I).iIri RDFS.rdfProperty) ∧ test x y := by
  rw [prop_edge,ip,ip]
  constructor
  · intro h
    obtain ⟨⟨q,rfl⟩,⟨r,rfl⟩⟩ := prop_pair hp h
    exact ⟨⟨q,rfl⟩,⟨r,rfl⟩,(law q r).mp h⟩
  · rintro ⟨⟨q,rfl⟩,⟨r,rfl⟩,h⟩
    exact (law q r).mpr h

theorem pc_pair (p : Pred) (hp : p = 1 ∨ p = 2) (test : U M → U M → Prop)
    (law : ∀ q c, member 0 c → (edge p (property q) c ↔ test (property q) c))
    (x y : U M) : (I).iext (prop p) x y ↔
      icext I x ((I).iIri RDFS.rdfProperty) ∧ icext I y ((I).iIri RDFS.rdfsClass) ∧ test x y := by
  have check : below (upperBound p) (rows (cc 1).val) = true ∧
      below (upperBound p) (cols (cc 0).val) = true := by
    clear law; revert p; decide +kernel
  change (I).iext (prop p) x y ↔ _ ∧ icext I y (cls 0) ∧ _
  rw [prop_edge,ip,classOf]
  constructor
  · intro h
    have e := edge_upper h
    have hx : member 1 x := (rows_iff 1 _ _).mp (below_at check.1 _ e)
    have hy : member 0 y := (cols_iff 0 _ _).mp (below_at check.2 _ e)
    obtain ⟨q,rfl⟩ := (member_ip _).mp hx
    exact ⟨⟨q,rfl⟩,hy,(law q y hy).mp h⟩
  · rintro ⟨⟨q,rfl⟩,hy,h⟩
    exact (law q y hy).mpr h

#print axioms no_first
#print axioms only_nil
#print axioms restrictions
#print axioms atNil
#print axioms pp_pair
#print axioms pc_pair
end L4Factoidal.OWL.RdfBased.Model.Expanded
