/-
OWL 2 Direct Semantics, second edition (11 December 2012), §§2.3–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A DlOntology represents a set of logical axioms in the object fragment.
Acceptance of a refutation certificate rules out every DirectSpec model
of this set. Failure to check a certificate yields no consistency result.
-/
import L4Factoidal.OWL.DirectCert
import L4Factoidal.OWL.TableauRefinement

namespace L4Factoidal.OWL

/-- Axiom membership for each part of a certificate checker's input.
Role inclusion and transitivity form the two parts of its role box.
Inverse properties are recorded separately. -/
def DlOntology.toDirect (O : DlOntology) : Direct.Ontology := fun a =>
  (∃ q ∈ O.tbox, a = .subClass q.1 q.2) ∨
  (∃ q ∈ O.rbox.subRole, a = .subProperty q.1 q.2) ∨
  (∃ r ∈ O.rbox.trans, a = .transitive r) ∨
  (∃ q ∈ O.inv, a = .inverse q.1 q.2) ∨
  (∃ q ∈ O.same, a = .same q.1 q.2) ∨
  (∃ φ ∈ O.abox, a = φ.toDirect)

/-- Order and repetition of the inputs cannot affect the ontology.
This concerns the denotation. A particular proof search can still
depend on the presentation and available fuel. -/
theorem DlOntology.toDirect_congr {P Q : DlOntology}
    (sub : ∀ q, q ∈ P.tbox ↔ q ∈ Q.tbox)
    (roles : ∀ q, q ∈ P.rbox.subRole ↔ q ∈ Q.rbox.subRole)
    (trans : ∀ r, r ∈ P.rbox.trans ↔ r ∈ Q.rbox.trans)
    (inv : ∀ q, q ∈ P.inv ↔ q ∈ Q.inv)
    (same : ∀ q, q ∈ P.same ↔ q ∈ Q.same)
    (facts : ∀ φ, φ ∈ P.abox ↔ φ ∈ Q.abox) :
    P.toDirect = Q.toDirect := by
  funext a
  simp only [toDirect, sub, roles, trans, inv, same, facts]

/-- The interpretation and assignment are unchanged in both directions.
In particular, the result places no finiteness condition on the domain. -/
theorem directModel_iff {δ : Type} (I : Interp δ) (σ : Ind → δ) (O : DlOntology) :
    DirectModel I σ O ↔ Direct.Model I σ O.toDirect := by
  constructor
  · rintro ⟨⟨roles, trans⟩, sub, inv, same, facts⟩ a h
    unfold RespectsTBox at sub
    rw [I.sem_eq_extension] at sub
    rcases h with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨r, hr, rfl⟩ |
      ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨φ, hφ, rfl⟩
    · exact sub q hq
    · exact roles q hq
    · exact trans r hr
    · exact inv q hq
    · exact same q hq
    · exact (satisfies_iff_direct I σ φ).mp (facts φ hφ)
  · intro model
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact fun q hq => model _ (.inr (.inl ⟨q, hq, rfl⟩))
    · exact fun r hr => model _ (.inr (.inr (.inl ⟨r, hr, rfl⟩)))
    · unfold RespectsTBox
      rw [I.sem_eq_extension]
      exact fun q hq => model _ (.inl ⟨q, hq, rfl⟩)
    · exact fun q hq => model _ (.inr (.inr (.inr (.inl ⟨q, hq, rfl⟩))))
    · exact fun q hq => model _ (.inr (.inr (.inr (.inr (.inl ⟨q, hq, rfl⟩)))))
    · intro φ hφ
      exact (satisfies_iff_direct I σ φ).mpr
        (model _ (.inr (.inr (.inr (.inr (.inr ⟨φ, hφ, rfl⟩))))))

theorem DlOntology.satisfiable_iff (O : DlOntology) :
    Direct.Satisfiable O.toDirect ↔
      ∃ (δ : Type) (I : Interp δ) (σ : Ind → δ), DirectModel I σ O := by
  simp only [Direct.Satisfiable, directModel_iff]

/-- A successful check refutes satisfiability under the separate
set-based specification for every choice of the saturation bound. -/
theorem checkCertFuel_direct {O : DlOntology} {fuel : Nat} {c : Cert}
    (checked : checkCertFuel O fuel c = true) : ¬ Direct.Satisfiable O.toDirect :=
  fun sat => checkCertFuel_sound checked (O.satisfiable_iff.mp sat)

/-- Soundness of the default-bound certificate checker. -/
theorem checkCert_direct {O : DlOntology} {c : Cert}
    (checked : checkCert O c = true) : ¬ Direct.Satisfiable O.toDirect :=
  checkCertFuel_direct checked

#print axioms DlOntology.toDirect_congr
#print axioms directModel_iff
#print axioms DlOntology.satisfiable_iff
#print axioms checkCertFuel_direct
#print axioms checkCert_direct

end L4Factoidal.OWL
