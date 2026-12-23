/-
OWL 2 Direct Semantics, Tables 1, 6 and 10, §§2.4–2.5.
https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Does p ∘ q ⊆ p imply transitivity of p in the presence of positive
q assertions? We read the composition left to right. The result is
about semantic consequence over axiom closures, with no bound on the
number of assertions, and leaves profile and DL eligibility separate.
-/
import L4Factoidal.OWL.DirectEditions

namespace L4Factoidal.OWL.DS.DirectChainLaw
open L4Factoidal.RDF Struct

inductive Source (p q : WfIri) : Axiom → Prop where
  | declaration : Source p q (.declaration ann k name)
  | chain : Source p q (.subObjectPropertyOf ann (.chain [.prop p,.prop q]) (.prop p))
  | fact : Source p q (.objectPropertyAssertion ann (.prop q) x y)

inductive Target (p : WfIri) : Axiom → Prop where
  | declaration : Target p (.declaration ann k name)
  | transitive : Target p (.objectPropertyCharacteristic ann .transitive (.prop p))

variable {V : Type} {D : DatatypeMap V} (v : Vocabulary D) {p q : WfIri}

/-- One interpretation works for any set of positive assertions on q.
The two-element object domain makes it possible to take p as inequality
and q as identity. Both relations and the composite are nonempty. -/
private def witness (p : WfIri) : Interpretation v Bool (Option V) where
  objNonempty := ⟨false⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c _ := c = thing
  obj r x y := if r = topObject then True else if r = bottomObject then False
    else if r = p then x ≠ y else x = y
  dp d _ _ := d = topData
  named _ := false
  anonymous _ := false
  datatype d y := d = rdfsLiteral ∨ ∃ a, D.space d a ∧ some a = y
  isNamed _ := True
  thing _ := rfl
  nothing _ := by decide
  topObject _ _ := by simp
  bottomObject _ _ := by simp [show bottomObject ≠ topObject by decide]
  topData _ _ := rfl
  bottomData _ _ := by decide
  literalTop _ := .inl rfl
  agrees _ ht _ := or_iff_right (fun eq => D.excludesLiteral (eq ▸ ht))
  named_mem _ _ := trivial

variable {P Q : Ontology} {a b : List Annotation}
    (source : ∀ t, P t → Source p q t)
    (target : ∀ t, Q t → Target p t)
    (rule : P (.subObjectPropertyOf a (.chain [.prop p,.prop q]) (.prop p)))
    (goal : Q (.objectPropertyCharacteristic b .transitive (.prop p)))
    (hp : p ≠ topObject ∧ p ≠ bottomObject) (hq : q ≠ topObject ∧ q ≠ bottomObject)
include source target rule goal hp hq

/-- With ordinary property names the consequence holds precisely for
the self-chain. No inequality between individual names is assumed. -/
theorem second : Entails v P Q ↔ p = q := by
  constructor
  · intro entails
    by_cases same : p = q
    · exact same
    let I := witness v p
    have edge (x y : Bool) : I.op (.prop p) x y ↔ x ≠ y := by
      simp [I,Interpretation.op,witness,hp.1,hp.2]
    have loop (x y : Bool) : I.op (.prop q) x y ↔ x = y := by
      simp [I,Interpretation.op,witness,hq.1,hq.2,Ne.symm same]
    have model : I.Model P := by
      apply I.satisfies_model
      intro t ht
      cases source t ht with
      | declaration => trivial
      | chain =>
        rintro x z ⟨y,xy,yz⟩
        have eq := (loop y z).mp ((I.chain_one (.prop q) y z).mp yz)
        exact eq ▸ xy
      | @fact _ x y =>
        apply (loop _ _).mpr
        cases x <;> cases y <;> rfl
    obtain ⟨σ,sat⟩ := entails _ _ I model
    have trans : ∀ x y z, I.op (.prop p) x y → I.op (.prop p) y z → I.op (.prop p) x z :=
      sat _ goal
    exact False.elim ((edge false false).mp (trans false true false
      ((edge _ _).mpr (by decide)) ((edge _ _).mpr (by decide))) rfl)
  · rintro rfl o d I ⟨σ,sat⟩
    refine ⟨σ,?_⟩
    intro t ht
    cases target t ht with
    | declaration => trivial
    | transitive =>
      exact ((I.reassign σ).holds_transitive_iff a (.prop p)).mpr (sat _ rule)

theorem first : FirstEdition.Entails v P Q ↔ p = q := by
  have left : FirstEdition.KeyFree P := by
    intro _ _ _ _ h
    cases source _ h
  have right : FirstEdition.KeyFree Q := by
    intro _ _ _ _ h
    cases target _ h
  exact (FirstEdition.keyFree_entails left right).trans (second v source target rule goal hp hq)

#print axioms second
#print axioms first
end L4Factoidal.OWL.DS.DirectChainLaw
