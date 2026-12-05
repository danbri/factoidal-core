import G1PublicKey

/-! Development-only mathematical refinement for the candidate G1 subgroup
predicate (#1436). The group-action laws below are explicit hypotheses,
not claims about the current projective implementation. -/
namespace EthereumConsensus.BLS.Eigenvalue

def beta : Nat :=
  0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffe

def eigenvalue : Int := -((0xd201000000010000 : Int) * 0xd201000000010000)

/-- Kind: closed arithmetic. Says: the eigenvalue polynomial is the actual
G1 subgroup order. Does not say: the order is prime. -/
theorem eigenvalue_order :
    eigenvalue * eigenvalue + eigenvalue + 1 = Int.ofNat EthereumConsensus.BLS.order := by
  decide

/-- Kind: closed arithmetic. Says: the proposed endomorphism coefficient
is canonical and nontrivial. Does not say: it acts on the curve group. -/
theorem beta_canonical : beta < modulus ∧ beta ≠ 1 := by
  decide

/-- Kind: closed arithmetic. Says: the proposed coefficient cubes to one
modulo the actual field modulus. Does not say: the modulus is prime. -/
theorem beta_cube : beta * beta * beta % modulus = 1 := by
  decide

/-- Kind: closed arithmetic. Says: the coefficient satisfies its
cyclotomic polynomial modulo the actual modulus.
Does not say: the induced point map satisfies the group identity. -/
theorem beta_cyclotomic : (beta * beta + beta + 1) % modulus = 0 := by
  decide

/-- Kind: conditional group-action refinement. Says: an eigenpoint of an
endomorphism satisfying the cyclotomic identity is annihilated by the
eigenvalue polynomial, given the displayed additive scalar-action laws.
Does not say: the concrete curve operations satisfy these laws. -/
theorem eigenvalue_implies_annihilator {P : Type}
    (add : P → P → P) (zero : P) (smul : Int → P → P) (phi : P → P)
    (hadd : ∀ a b q, add (smul a q) (smul b q) = smul (a + b) q)
    (hmul : ∀ a b q, smul a (smul b q) = smul (a * b) q)
    (hone : ∀ q, smul 1 q = q)
    (hcomm : ∀ a q, phi (smul a q) = smul a (phi q))
    (hcyclo : ∀ q, add (add (phi (phi q)) (phi q)) q = zero)
    (k : Int) (q : P) (heig : phi q = smul k q) :
    smul (k * k + k + 1) q = zero := by
  have hphi2 : phi (phi q) = smul (k * k) q := by
    calc
      phi (phi q) = phi (smul k q) := congrArg phi heig
      _ = smul k (phi q) := hcomm k q
      _ = smul k (smul k q) := congrArg (smul k) heig
      _ = smul (k * k) q := hmul k k q
  calc
    smul (k * k + k + 1) q =
        add (smul (k * k + k) q) (smul 1 q) :=
      (hadd (k * k + k) 1 q).symm
    _ = add (add (smul (k * k) q) (smul k q)) (smul 1 q) :=
      congrArg (fun t => add t (smul 1 q)) (hadd (k * k) k q).symm
    _ = add (add (phi (phi q)) (phi q)) q := by
      rw [hphi2, heig, hone]
    _ = zero := hcyclo q

/-- Kind: conditional refinement. Says: the candidate BLS eigenvalue
implies annihilation by the actual G1 order under the stated group laws.
Does not say: compressed-key admission, projective arithmetic, or the
converse is refined. -/
theorem fast_implies_order {P : Type}
    (add : P → P → P) (zero : P) (smul : Int → P → P) (phi : P → P)
    (hadd : ∀ a b q, add (smul a q) (smul b q) = smul (a + b) q)
    (hmul : ∀ a b q, smul a (smul b q) = smul (a * b) q)
    (hone : ∀ q, smul 1 q = q)
    (hcomm : ∀ a q, phi (smul a q) = smul a (phi q))
    (hcyclo : ∀ q, add (add (phi (phi q)) (phi q)) q = zero)
    (q : P) (heig : phi q = smul eigenvalue q) :
    smul (Int.ofNat EthereumConsensus.BLS.order) q = zero := by
  have h := eigenvalue_implies_annihilator add zero smul phi hadd hmul hone hcomm hcyclo eigenvalue q heig
  rw [eigenvalue_order] at h
  exact h

#print axioms EthereumConsensus.BLS.Eigenvalue.eigenvalue_order
#print axioms EthereumConsensus.BLS.Eigenvalue.beta_canonical
#print axioms EthereumConsensus.BLS.Eigenvalue.beta_cube
#print axioms EthereumConsensus.BLS.Eigenvalue.beta_cyclotomic
#print axioms EthereumConsensus.BLS.Eigenvalue.eigenvalue_implies_annihilator
#print axioms EthereumConsensus.BLS.Eigenvalue.fast_implies_order

end EthereumConsensus.BLS.Eigenvalue
