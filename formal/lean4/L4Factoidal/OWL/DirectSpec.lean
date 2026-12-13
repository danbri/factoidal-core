/-
OWL 2 Direct Semantics, second edition (11 December 2012).
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Object fragment of §§2.2–2.5, Tables 4, 5, 6 and 10. Names stand for
vocabulary symbols in an already formed structural ontology. Built-in
classes have dedicated constructors. Named properties here are ordinary
object properties. Class and property extensions may be infinite.

The ontology argument denotes the logical axioms of the axiom closure.
There are no anonymous individuals, data properties, keys or datatype
maps in this fragment. With named individuals only, a model is an
interpretation satisfying all axioms under one interpretation of names.
-/
namespace L4Factoidal.OWL

abbrev Role := String
abbrev Ind := String

/-- Class expressions. One constructor per OWL construct in scope. -/
inductive Concept where
  | atom    (name : String)          -- class name (IRI)
  | top                              -- owl:Thing
  | bot                              -- owl:Nothing
  | neg     (c : Concept)            -- ObjectComplementOf
  | conj    (c d : Concept)          -- ObjectIntersectionOf (binary)
  | disj    (c d : Concept)          -- ObjectUnionOf (binary)
  | all     (r : Role) (c : Concept) -- ObjectAllValuesFrom
  | ex      (r : Role) (c : Concept) -- ObjectSomeValuesFrom
  | atLeast (n : Nat) (r : Role)     -- ObjectMinCardinality n r
  | atMost  (n : Nat) (r : Role)     -- ObjectMaxCardinality n r
  | atLeastQ (n : Nat) (r : Role) (c : Concept)  -- ObjectMinCardinality n r C
  | atMostQ  (n : Nat) (r : Role) (c : Concept)  -- ObjectMaxCardinality n r C
deriving Repr, DecidableEq

/-- An interpretation over a domain `δ`: class extensions and role
    extensions (the OWL 2 Direct Semantics `·^C` and `·^OP` maps). -/
structure Interp (δ : Type) where
  concept : String → δ → Prop
  role    : Role → δ → δ → Prop

namespace Direct

/-- At least n distinct members of a set, even when the set is infinite. -/
def AtLeast {δ : Type} (n : Nat) (P : δ → Prop) : Prop :=
  ∃ f : Fin n → δ, (∀ i j, f i = f j → i = j) ∧ ∀ i, P (f i)

/-- Class extensions, Table 4. Counting is over domain elements. -/
def extension {δ : Type} (I : Interp δ) : Concept → δ → Prop
  | .atom a, x => I.concept a x
  | .top, _ => True
  | .bot, _ => False
  | .neg c, x => ¬ extension I c x
  | .conj c d, x => extension I c x ∧ extension I d x
  | .disj c d, x => extension I c x ∨ extension I d x
  | .all r c, x => ∀ y, I.role r x y → extension I c y
  | .ex r c, x => ∃ y, I.role r x y ∧ extension I c y
  | .atLeast n r, x => AtLeast n (fun y => I.role r x y)
  | .atMost n r, x => ¬ AtLeast (n + 1) (fun y => I.role r x y)
  | .atLeastQ n r c, x => AtLeast n (fun y => I.role r x y ∧ extension I c y)
  | .atMostQ n r c, x => ¬ AtLeast (n + 1) (fun y => I.role r x y ∧ extension I c y)

/-- Logical axioms for binary class and property relationships and
named assertions. Equivalence and disjointness here are binary. -/
inductive Axiom where
  | subClass (c d : Concept)
  | equivalent (c d : Concept)
  | disjoint (c d : Concept)
  | subProperty (r s : Role)
  | inverse (r s : Role)
  | transitive (r : Role)
  | classAssertion (i : Ind) (c : Concept)
  | propertyAssertion (r : Role) (a b : Ind)
  | same (a b : Ind)
  | different (a b : Ind)

/-- Tables 5, 6 and 10. The total individual interpretation σ ensures
that the object domain is inhabited. There is no unique-name assumption. -/
def holds {δ : Type} (I : Interp δ) (σ : Ind → δ) : Axiom → Prop
  | .subClass c d => ∀ x, extension I c x → extension I d x
  | .equivalent c d => ∀ x, extension I c x ↔ extension I d x
  | .disjoint c d => ∀ x, ¬ (extension I c x ∧ extension I d x)
  | .subProperty r s => ∀ x y, I.role r x y → I.role s x y
  | .inverse r s => ∀ x y, I.role r x y ↔ I.role s y x
  | .transitive r => ∀ x y z, I.role r x y → I.role r y z → I.role r x z
  | .classAssertion i c => extension I c (σ i)
  | .propertyAssertion r a b => I.role r (σ a) (σ b)
  | .same a b => σ a = σ b
  | .different a b => σ a ≠ σ b

/-- The set of logical axioms. No finiteness assumption is needed. -/
abbrev Ontology := Axiom → Prop

def Model {δ : Type} (I : Interp δ) (σ : Ind → δ) (O : Ontology) : Prop :=
  ∀ a, O a → holds I σ a

def Satisfiable (O : Ontology) : Prop :=
  ∃ (δ : Type) (I : Interp δ) (σ : Ind → δ), Model I σ O

def Entails (P Q : Ontology) : Prop :=
  ∀ (δ : Type) (I : Interp δ) (σ : Ind → δ), Model I σ P → Model I σ Q

theorem domain_nonempty {δ : Type} (σ : Ind → δ) : Nonempty δ := ⟨σ ""⟩

theorem entails_refl (P : Ontology) : Entails P P := fun _ _ _ h => h

theorem entails_trans {P Q R : Ontology} (h : Entails P Q) (k : Entails Q R) :
    Entails P R := fun δ I σ hp => k δ I σ (h δ I σ hp)

theorem inconsistent_entails {P Q : Ontology} (h : ¬ Satisfiable P) :
    Entails P Q := fun δ I σ hp => False.elim (h ⟨δ, I, σ, hp⟩)

end Direct
end L4Factoidal.OWL
