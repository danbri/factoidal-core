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


/-- Development model of the affine endomorphism used by the native probe. -/
def affinePhi (q : AffinePoint) : AffinePoint :=
  ⟨beta * q.x % modulus, q.y⟩

private def cubeMod (x : Nat) : Nat :=
  ((x * x % modulus) * x) % modulus

/-- Kind: field arithmetic refinement. Says: the proposed map preserves
the actual reduced cubic term for every natural x.
Does not say: the modulus is prime or the point map is a group homomorphism. -/
theorem cubeMod_phi (x : Nat) :
    cubeMod (beta * x % modulus) = cubeMod x := by
  unfold cubeMod
  simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
  have h : beta * x * (beta * x) * (beta * x) =
      (beta * beta * beta) * (x * x * x) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [h, ← Nat.mod_mul_mod (beta * beta * beta) (x * x * x) modulus,
    beta_cube, Nat.one_mul]

/-- Kind: concrete coordinate-check refinement. Says: for canonical x,
the candidate affine map preserves the actual public coordinateChecks verdict,
including rejection, y canonicality and the sign bit.
Does not say: subgroup checks, projective arithmetic or group law are refined. -/
theorem coordinateChecks_phi (q : AffinePoint) (sign : Bool)
    (hx : q.x < modulus) :
    coordinateChecks (affinePhi q) sign = coordinateChecks q sign := by
  have hp : 0 < modulus := by decide
  have h1 : decide (beta * q.x % modulus < modulus) = true := by
    simp [Nat.mod_lt _ hp]
  have h2 : decide (q.x < modulus) = true := by simp [hx]
  change
    (decide (beta * q.x % modulus < modulus) &&
      decide (q.y < modulus) &&
      (q.y * q.y % modulus == (cubeMod (beta * q.x % modulus) + 4) % modulus) &&
      (largeY q.y == sign)) =
    (decide (q.x < modulus) && decide (q.y < modulus) &&
      (q.y * q.y % modulus == (cubeMod q.x + 4) % modulus) &&
      (largeY q.y == sign))
  rw [h1, h2, cubeMod_phi]

/-- Kind: conditional group-action refinement. Says: an order-annihilated
point is an eigenpoint if every such point belongs to the cyclic subgroup
generated by a known eigenpoint and scalar composition/commutation hold.
Does not say: cyclicity or the generator relation is proved for this curve. -/
theorem order_implies_fast {P : Type}
    (zero : P) (smul : Int → P → P) (phi : P → P) (generator : P)
    (hmul : ∀ a b q, smul a (smul b q) = smul (a * b) q)
    (hcomm : ∀ a q, phi (smul a q) = smul a (phi q))
    (hgen : phi generator = smul eigenvalue generator)
    (hcyclic : ∀ q, smul (Int.ofNat EthereumConsensus.BLS.order) q = zero →
      ∃ n : Int, q = smul n generator)
    (q : P) (hq : smul (Int.ofNat EthereumConsensus.BLS.order) q = zero) :
    phi q = smul eigenvalue q := by
  obtain ⟨n, hn⟩ := hcyclic q hq
  calc
    phi q = phi (smul n generator) := congrArg phi hn
    _ = smul n (phi generator) := hcomm n generator
    _ = smul n (smul eigenvalue generator) := congrArg (smul n) hgen
    _ = smul (n * eigenvalue) generator := hmul n eigenvalue generator
    _ = smul (eigenvalue * n) generator := by rw [Int.mul_comm n eigenvalue]
    _ = smul eigenvalue (smul n generator) := (hmul eigenvalue n generator).symm
    _ = smul eigenvalue q := congrArg (smul eigenvalue) hn.symm

#print axioms EthereumConsensus.BLS.Eigenvalue.cubeMod_phi
#print axioms EthereumConsensus.BLS.Eigenvalue.coordinateChecks_phi
#print axioms EthereumConsensus.BLS.Eigenvalue.order_implies_fast

end EthereumConsensus.BLS.Eigenvalue
