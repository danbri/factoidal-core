/-
OWL 2 Direct Semantics, second edition (11 December 2012), §§2.3.7–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The ontology argument is the set of axioms in the axiom closure with
anonymous individuals already standardised apart. DirectImportsModel
also gives the equivalent condition with an assignment per source.

These are mathematical relations over fixed D and V. As in §2.5,
the OWL reading presumes structural objects over that vocabulary and
a datatype map agreeing on each OWL datatype it includes. The typed
interface below records these premises. Grammar, DL restrictions and
decidability are separate from the truth conditions.
-/
import L4Factoidal.OWL.DirectAxioms
import L4Factoidal.OWL.DirectScope

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF Struct

abbrev Ontology := Axiom → Prop

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}

namespace Interpretation

variable (I : Interpretation v Obj Data)

/-- §2.3.7 uses the same interpretation for every axiom. -/
def Satisfies (O : Ontology) : Prop := ∀ a, O a → I.holds a

/-- §2.4 keeps all components, including NAMED and the values of
named individuals, fixed except for the anonymous assignment. -/
def reassign (σ : String → Obj) : Interpretation v Obj Data :=
  { I with anonymous := σ }

def Model (O : Ontology) : Prop :=
  ∃ σ : String → Obj, (I.reassign σ).Satisfies O

@[simp] theorem reassign_self : I.reassign I.anonymous = I := rfl
@[simp] theorem reassign_twice (σ τ : String → Obj) :
    (I.reassign σ).reassign τ = I.reassign τ := rfl

theorem satisfies_model {O : Ontology} (h : I.Satisfies O) : I.Model O :=
  ⟨I.anonymous, h⟩

@[simp] theorem model_reassign (σ : String → Obj) (O : Ontology) :
    (I.reassign σ).Model O ↔ I.Model O := Iff.rfl

theorem model_subset {P Q : Ontology} (h : I.Model P) (sub : ∀ a, Q a → P a) :
    I.Model Q := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, fun a ha => hσ a (sub a ha)⟩

/-- Existential choices cannot in general be made independently for
two sets of axioms that share an anonymous individual. -/
theorem model_union (P Q : Ontology) :
    I.Model (fun a => P a ∨ Q a) ↔
      ∃ σ, (I.reassign σ).Satisfies P ∧ (I.reassign σ).Satisfies Q := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨σ, fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩
  · rintro ⟨σ, hp, hq⟩
    exact ⟨σ, fun a ha => ha.elim (hp a) (hq a)⟩

end Interpretation

/-! ## Inference problems, §2.5 -/

variable (v : Vocabulary D)

def Satisfiable (O : Ontology) : Prop :=
  ∃ (Obj Data : Type) (I : Interpretation v Obj Data), I.Model O

def Entails (P Q : Ontology) : Prop :=
  ∀ (Obj Data : Type) (I : Interpretation v Obj Data), I.Model P → I.Model Q

def Equivalent (P Q : Ontology) : Prop := Entails v P Q ∧ Entails v Q P

def Equisatisfiable (P Q : Ontology) : Prop := Satisfiable v P ↔ Satisfiable v Q

def ClassSatisfiable (O : Ontology) (c : ClassExpr) : Prop :=
  ∃ (Obj Data : Type) (I : Interpretation v Obj Data), I.Model O ∧ ∃ x, I.expr c x

def Subsumed (O : Ontology) (c d : ClassExpr) : Prop :=
  ∀ (Obj Data : Type) (I : Interpretation v Obj Data), I.Model O →
    ∀ x, I.expr c x → I.expr d x

def IsInstance (O : Ontology) (i : WfIri) (c : ClassExpr) : Prop :=
  ∀ (Obj Data : Type) (I : Interpretation v Obj Data), I.Model O → I.expr c (I.named i)

theorem satisfiable_iff_satisfied (O : Ontology) :
    Satisfiable v O ↔ ∃ (Obj Data : Type) (I : Interpretation v Obj Data), I.Satisfies O := by
  constructor
  · rintro ⟨o, d, I, σ, h⟩
    exact ⟨o, d, I.reassign σ, h⟩
  · rintro ⟨o, d, I, h⟩
    exact ⟨o, d, I, I.satisfies_model h⟩

/-- On the right, satisfaction of the premise suffices, but the
conclusion can still choose its own anonymous assignment. -/
theorem entails_iff_satisfaction (P Q : Ontology) :
    Entails v P Q ↔ ∀ (Obj Data : Type) (I : Interpretation v Obj Data),
      I.Satisfies P → I.Model Q := by
  constructor
  · exact fun h _ _ I hp => h _ _ I (I.satisfies_model hp)
  · rintro h _ _ I ⟨σ, hσ⟩
    exact h _ _ (I.reassign σ) hσ

theorem entails_refl (O : Ontology) : Entails v O O := fun _ _ _ h => h

theorem entails_trans {P Q R : Ontology} (h : Entails v P Q) (k : Entails v Q R) :
    Entails v P R := fun o d I hp => k o d I (h o d I hp)

theorem entails_unsatisfiable_iff {P Q : Ontology} (hq : ¬ Satisfiable v Q) :
    Entails v P Q ↔ ¬ Satisfiable v P := by
  constructor
  · rintro h ⟨o, d, I, hp⟩
    exact hq ⟨o, d, I, h o d I hp⟩
  · exact fun hp o d I h => False.elim (hp ⟨o, d, I, h⟩)

theorem equivalent_equisatisfiable {P Q : Ontology} (h : Equivalent v P Q) :
    Equisatisfiable v P Q := by
  constructor
  · rintro ⟨o, d, I, hp⟩
    exact ⟨o, d, I, h.1 o d I hp⟩
  · rintro ⟨o, d, I, hq⟩
    exact ⟨o, d, I, h.2 o d I hq⟩

theorem subsumed_iff (O : Ontology) (c d : ClassExpr) :
    Subsumed v O c d ↔ ¬ ClassSatisfiable v O (.intersection [c, .complement d]) := by
  have meet (o b : Type) (I : Interpretation v o b) (x : o) :
      I.expr (.intersection [c, .complement d]) x ↔ I.expr c x ∧ ¬ I.expr d x := by
    rw [Interpretation.expr]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Interpretation.expr]
  constructor
  · rintro h ⟨o, b, I, hm, x, hx⟩
    obtain ⟨hc, hd⟩ := (meet o b I x).mp hx
    exact hd (h o b I hm x hc)
  · intro h o b I hm x hc
    exact Classical.byContradiction fun hd => h ⟨o, b, I, hm, x, (meet o b I x).mpr ⟨hc, hd⟩⟩

/-- Two inputs to an OWL question share a datatype map and a vocabulary.
The reference supplies the standard datatype meanings on this carrier.
The actual map can name a subset, or include additional datatypes. -/
structure Context (standard : DatatypeMap V) where
  map : DatatypeMap V
  agrees : map.AgreesWith standard
  vocab : Vocabulary map

namespace Context
variable {standard : DatatypeMap V} (C : Context standard)

abbrev Theory := { O : Ontology // ∀ a, O a → Scope.axiom C.vocab a }

def Consistent (P : C.Theory) : Prop := Satisfiable C.vocab P.val

def Consequence (P Q : C.Theory) : Prop := Entails C.vocab P.val Q.val

end Context

#print axioms Interpretation.model_union
#print axioms satisfiable_iff_satisfied
#print axioms entails_iff_satisfaction
#print axioms entails_unsatisfiable_iff
#print axioms subsumed_iff
#print axioms equivalent_equisatisfiable

end L4Factoidal.OWL.DS
