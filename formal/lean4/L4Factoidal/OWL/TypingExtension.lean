/-
OWL 2 Structural Specification §5.8, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Typing_Constraints_of_OWL_2_DL

Distinguish incomplete declaration coverage from incompatible uses.
Adding declarations can fix the former. No axiom extension can fix
the latter. The existence claim concerns typing alone, with no claim
about reserved vocabulary, syntax, import resolution or satisfiability.
-/
import L4Factoidal.OWL.EntityTyping

namespace L4Factoidal.OWL.Struct.DL
open Structural L4Factoidal.RDF

/-- Two types can be declared for the same name under §5.8.1. -/
def CompatibleKinds (k l : EntityKind) : Prop :=
  (PropertyKind k → PropertyKind l → k = l) ∧
  (k = .cls → l ≠ .datatype) ∧ (l = .cls → k ≠ .datatype)

variable {ax bx : AxiomId → Prop} {k l : EntityKind} {i : WfIri}

theorem CompatibleKinds.symm (h : CompatibleKinds k l) : CompatibleKinds l k :=
  ⟨fun hl hk => (h.1 hk hl).symm,h.2.2,h.2.1⟩

/-- Include declared types even when a declaration is their only occurrence.
Table 5 declarations can themselves rule out a competing use. -/
def CompatibleUses (ax : AxiomId → Prop) : Prop :=
  ∀ k i, Occurs ax k i → ∀ l, Occurs ax l i ∨ Builtin l i → CompatibleKinds k l

def Covered (ax : AxiomId → Prop) : Prop :=
  ∀ k i, k ≠ .namedIndividual → Occurs ax k i → Declared ax k i

theorem Declared.occurs_or_builtin (decl : Declared ax k i) : Occurs ax k i ∨ Builtin k i := by
  rcases decl with h | ⟨_,h⟩
  · exact Or.inr h
  · exact Or.inl (.declaration h)

private theorem compatible {k l : EntityKind} (h : CompatibleUses ax)
    (x : Declared ax k i) (y : Declared ax l i) : CompatibleKinds k l := by
  rcases x.occurs_or_builtin with a | a
  · exact h _ _ a _ y.occurs_or_builtin
  rcases y.occurs_or_builtin with b | b
  · exact (h _ _ b _ (.inr a)).symm
  obtain rfl := Builtin.disjoint a b
  exact ⟨fun _ _ => rfl,by rintro rfl; decide,by rintro rfl; decide⟩

theorem Typing.compatible (typed : Typing ax) : CompatibleUses ax := by
  intro k i use l other
  have left : k ≠ .namedIndividual → Declared ax k i := fun hk => typed.1 k i hk use
  have right : l ≠ .namedIndividual → Declared ax l i := fun hl =>
    other.elim (typed.1 l i hl) Or.inl
  refine ⟨fun hk hl => typed.2.1 _ _ _ hk hl (left ?_) (right ?_),?_,?_⟩
  · rintro rfl
    exact hk
  · rintro rfl
    exact hl
  · rintro rfl rfl
    exact typed.2.2 i (left (by decide)) (right (by decide))
  · rintro rfl rfl
    exact typed.2.2 i (right (by decide)) (left (by decide))

theorem typing_iff : Typing ax ↔ Covered ax ∧ CompatibleUses ax := by
  refine ⟨fun t => ⟨t.1,t.compatible⟩,?_⟩
  rintro ⟨covered,uses⟩
  exact ⟨covered, fun _ _ _ hk hl x y => (compatible uses x y).1 hk hl,
    fun _ x y => (compatible uses x y).2.1 rfl rfl⟩

theorem CompatibleUses.subset (ok : CompatibleUses bx) (sub : ∀ a, ax a → bx a) :
    CompatibleUses ax := by
  have extend {k i} : Occurs ax k i → Occurs bx k i :=
    fun ⟨a,h,use⟩ => ⟨a,sub a h,use⟩
  exact fun _ _ x _ y => ok _ _ (extend x) _ (y.imp_left extend)

/-- Add only missing mandatory declarations, with no annotations.
This is an existence witness. It does not modify any supplied document. -/
def withDeclarations (ax : AxiomId → Prop) (a : AxiomId) : Prop :=
  ax a ∨ ∃ k i, k ≠ .namedIndividual ∧ Occurs ax k i ∧ ¬ Declared ax k i ∧
    a = .declaration (fun _ => False) k i

theorem withDeclarations_occurs : Occurs (withDeclarations ax) k i ↔ Occurs ax k i := by
  refine ⟨?_,fun ⟨a,h,p⟩ => ⟨a,.inl h,p⟩⟩
  rintro ⟨a,h,use⟩
  rcases h with h | ⟨l,j,_,occ,_,rfl⟩
  · exact ⟨a,h,use⟩
  have eq : k = l ∧ i = j := by
    cases k <;> simp [Entity.inAxiom, Uses, Entity.inBody, Entity.annotationUse,
      Entity.annotationBody, Datatype.inAxiom, Datatype.inBody, Datatype.annotations,
      eq_comm] at use ⊢ <;> exact use
  exact eq.1.symm ▸ eq.2.symm ▸ occ

theorem withDeclarations_covered (ax : AxiomId → Prop) : Covered (withDeclarations ax) := by
  intro k i hk use
  by_cases old : Declared ax k i
  · rcases old with h | ⟨anns,h⟩
    · exact .inl h
    · exact .inr ⟨anns,.inl h⟩
  · exact .inr ⟨_,.inr ⟨k,i,hk,withDeclarations_occurs.mp use,old,rfl⟩⟩

theorem withDeclarations_typed : Typing (withDeclarations ax) ↔ CompatibleUses ax := by
  rw [typing_iff, and_iff_right (withDeclarations_covered ax)]
  simp only [CompatibleUses,withDeclarations_occurs]

theorem compatible_iff_extension :
    CompatibleUses ax ↔ ∃ bx, (∀ a, ax a → bx a) ∧ Typing bx :=
  ⟨fun h => ⟨withDeclarations ax,fun _ ha => .inl ha,withDeclarations_typed.mpr h⟩,
    fun ⟨_,sub,t⟩ => t.compatible.subset sub⟩

#print axioms CompatibleKinds.symm
#print axioms Declared.occurs_or_builtin
#print axioms Typing.compatible
#print axioms typing_iff
#print axioms CompatibleUses.subset
#print axioms withDeclarations_occurs
#print axioms withDeclarations_covered
#print axioms withDeclarations_typed
#print axioms compatible_iff_extension
end L4Factoidal.OWL.Struct.DL
