/-
OWL 2 Direct Semantics, both editions, Tables 4, 5 and 9, §§2.4–2.5.
https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
OWL 2 Mapping to RDF Graphs, Tables 13, 15 and 18.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Compare the forms in WebOnt-cardinality-001 through 004 and the
class equivalence suggested by 006. Replacing these axioms inside a
larger axiom closure preserves the individual names used by the 2009
key condition. The comparison assumes a common vocabulary, datatype
map and structural reading. Mapping a given graph and proving an
RDF-Based entailment are separate obligations.
-/
import L4Factoidal.OWL.DirectCardinalBounds
import L4Factoidal.OWL.DirectKeyEditions
import L4Factoidal.OWL.StructuralArity

namespace L4Factoidal.OWL.DS.ExactBounds
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}

/-- One qualifying condition shared by all three expressions. -/
inductive Restriction where
  | object (p : ObjPropExpr) (q : Option ClassExpr)
  | data (p : WfIri) (q : Option DataRange)

def Restriction.equal (n : Nat) : Restriction → ClassExpr
  | .object p q => .exactCard n p q
  | .data p q => .dataExactCard n p q

def Restriction.lower (n : Nat) : Restriction → ClassExpr
  | .object p q => .minCard n p q
  | .data p q => .dataMinCard n p q

def Restriction.upper (n : Nat) : Restriction → ClassExpr
  | .object p q => .maxCard n p q
  | .data p q => .dataMaxCard n p q

/-- Both bounds count the same set of distinct successors or values. -/
theorem membership (I : Interpretation v Obj Data) (r : Restriction) (n : Nat) (x : Obj) :
    I.expr (r.equal n) x ↔ I.expr (r.lower n) x ∧ I.expr (r.upper n) x := by
  cases r with
  | object p q => exact I.exact_iff_bounds n p q x
  | data p q => simp only [Restriction.equal,Restriction.lower,Restriction.upper,Interpretation.expr]

theorem intersection (I : Interpretation v Obj Data) (r : Restriction) (n : Nat) :
    I.expr (.intersection [r.upper n, r.lower n]) = I.expr (r.equal n) := by
  funext x
  apply propext
  rw [membership,Interpretation.expr]
  simp [and_comm]

/-- Zero is a useful boundary for the structural profiles. Its lower
bound holds on every domain, even when no individual satisfies the
qualifier. The remaining upper bound has the same extension. -/
theorem zero (I : Interpretation v Obj Data) (r : Restriction) :
    I.expr (r.equal 0) = I.expr (r.upper 0) := by
  funext x
  apply propext
  rw [membership]
  apply and_iff_right
  have empty {α : Type} (P : α → Prop) : Direct.AtLeast 0 P :=
    ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  cases r <;> simp only [Restriction.lower,Interpretation.expr] <;> exact empty _

/-- The extension of a raw one-element intersection equals the extension
of its member. The OWL 2 structural arity condition rejects that raw
constructor. The singleton RDF list maps to its member directly. -/
theorem singleton (I : Interpretation v Obj Data) (c : ClassExpr) :
    I.expr (.intersection [c]) = I.expr c ∧ ¬ Arity.expr (.intersection [c]) := by
  constructor
  · funext x
    apply propext
    rw [Interpretation.expr]
    simp
  · intro well
    have two : Arity.Two (Structural.images Structural.classId [c]) :=
      ((Arity.expr_iff _).mp well).1
    simpa using (Arity.two_images_iff _ _).mp two

/-- The exact count splits into two subclass axioms with arbitrary annotations.
The same assignment must satisfy both bounds. -/
theorem subclass (I : Interpretation v Obj Data) (c : ClassExpr) (r : Restriction)
    (n : Nat) (α β γ : List Annotation) :
    I.holds (.subClassOf α c (r.equal n)) ↔
      I.holds (.subClassOf β c (r.lower n)) ∧ I.holds (.subClassOf γ c (r.upper n)) := by
  constructor
  · intro h
    exact ⟨fun x hx => ((membership I r n x).mp (h x hx)).1,
           fun x hx => ((membership I r n x).mp (h x hx)).2⟩
  · rintro ⟨lo,hi⟩ x hx
    exact (membership I r n x).mpr ⟨lo x hx,hi x hx⟩

/-! ## Replacement in a common axiom closure -/

open FirstEdition (occurs mentions inClass)

private theorem occurs_add (O P : Ontology) (i : WfIri) :
    occurs (fun a => O a ∨ P a) i ↔ occurs O i ∨ occurs P i := by
  constructor
  · rintro ⟨a,h | h,mem⟩
    · exact .inl ⟨a,h,mem⟩
    · exact .inr ⟨a,h,mem⟩
  · rintro (⟨a,h,mem⟩ | ⟨a,h,mem⟩)
    · exact ⟨a,.inl h,mem⟩
    · exact ⟨a,.inr h,mem⟩

/-- A key in the surrounding ontology may depend on individual
names appearing only inside one of the replaced expressions. -/
private theorem key_context (I : Interpretation v Obj Data) (P Q : Ontology)
    (names : ∀ i, occurs P i ↔ occurs Q i) (a : Axiom) :
    FirstEdition.holds I P a ↔ FirstEdition.holds I Q a := by
  have same : FirstEdition.isNamed I P = FirstEdition.isNamed I Q := by
    funext x
    apply propext
    change (∃ i, I.named i = x ∧ occurs P i) ↔ ∃ i, I.named i = x ∧ occurs Q i
    simp only [names]
  cases a with
  | hasKey => simp only [FirstEdition.holds,same]
  | _ => rfl

private theorem second_add (I : Interpretation v Obj Data) (O P : Ontology) :
    I.Satisfies (fun a => O a ∨ P a) ↔ I.Satisfies O ∧ I.Satisfies P :=
  ⟨fun h => ⟨fun a ha => h a (.inl ha),fun a ha => h a (.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

private theorem first_add (I : Interpretation v Obj Data) (O P : Ontology)
    (free : FirstEdition.KeyFree P) :
    FirstEdition.Satisfies I (fun a => O a ∨ P a) ↔
      (∀ a, O a → FirstEdition.holds I (fun u => O u ∨ P u) a) ∧ I.Satisfies P := by
  have independent (a) (ha : P a) :
      FirstEdition.holds I (fun u => O u ∨ P u) a ↔ I.holds a := by
    cases a with
    | hasKey => exact (free _ _ _ _ ha).elim
    | _ => rfl
  exact ⟨fun h => ⟨fun a ha => h a (.inl ha),fun a ha => (independent a ha).mp (h a (.inr ha))⟩,
    fun h a ha => ha.elim (h.1 a) (fun hp => (independent a hp).mpr (h.2 a hp))⟩

/-- Mutual entailment within each edition. The two editions may still
disagree on whether an ontology containing keys is satisfiable. -/
def Both (v : Vocabulary D) (P Q : Ontology) : Prop :=
  Equivalent v P Q ∧ FirstEdition.Entails v P Q ∧ FirstEdition.Entails v Q P

/-- Replace key-free axiom sets with the same satisfaction conditions
and named-individual occurrences. The context O may include keys,
declarations, annotations and shared anonymous individuals. -/
theorem replace (v : Vocabulary D) (O P Q : Ontology)
    (left : FirstEdition.KeyFree P) (right : FirstEdition.KeyFree Q)
    (names : ∀ i, occurs P i ↔ occurs Q i)
    (sat : ∀ U W (I : Interpretation v U W), I.Satisfies P ↔ I.Satisfies Q) :
    Both v (fun a => O a ∨ P a) (fun a => O a ∨ Q a) := by
  let A : Ontology := fun a => O a ∨ P a
  let B : Ontology := fun a => O a ∨ Q a
  have same (i) : occurs A i ↔ occurs B i := by
    rw [occurs_add,occurs_add,names]
  have second (U W) (I : Interpretation v U W) : I.Model A ↔ I.Model B := by
    apply exists_congr
    intro σ
    rw [second_add,second_add,sat]
  have first (U W) (I : Interpretation v U W) :
      FirstEdition.Model I A ↔ FirstEdition.Model I B := by
    apply exists_congr
    intro σ
    rw [first_add _ _ _ left,first_add _ _ _ right,sat]
    apply and_congr_left
    intro _
    exact forall_congr' fun a => forall_congr' fun _ => key_context _ A B same a
  exact ⟨⟨fun _ _ I => (second _ _ I).mp,fun _ _ I => (second _ _ I).mpr⟩,
    fun _ _ I => (first _ _ I).mp,fun _ _ I => (first _ _ I).mpr⟩

/-! ## Axiom forms -/

variable (v : Vocabulary D) (O : Ontology) (c : ClassExpr) (r : Restriction)
    (n : Nat) (α β γ : List Annotation)

private theorem named (i : WfIri) :
    (inClass i (r.lower n) ↔ inClass i (r.equal n)) ∧
    (inClass i (r.upper n) ↔ inClass i (r.equal n)) := by
  cases r <;> simp only [Restriction.equal,Restriction.lower,Restriction.upper,
    inClass,iff_self,and_self]

private theorem namesOfIntersection (i : WfIri) :
    inClass i (.intersection [r.upper n,r.lower n]) ↔ inClass i (r.equal n) := by
  rw [inClass]
  simp [(named r n i).1,(named r n i).2]

/-- Two subclass axioms may replace the exact count in either direction.
The value n, the property and the qualifier are unchanged. -/
theorem split_subclass :
    Both v (fun a => O a ∨ a = .subClassOf α c (r.equal n))
      (fun a => O a ∨ a = .subClassOf β c (r.lower n) ∨ a = .subClassOf γ c (r.upper n)) := by
  apply replace v O (fun a => a = .subClassOf α c (r.equal n))
    (fun a => a = .subClassOf β c (r.lower n) ∨ a = .subClassOf γ c (r.upper n))
  · simp [FirstEdition.KeyFree]
  · simp [FirstEdition.KeyFree]
  · intro i
    simp [occurs,or_and_right,exists_or,mentions,(named r n i).1,(named r n i).2]
  · intro U W I
    simpa [Interpretation.Satisfies,or_imp,forall_and] using subclass I c r n α β γ

/-- In the superclass position the intersection of both bounds has
exactly the same effect as one exact count. -/
theorem subclass_intersection :
    Both v (fun a => O a ∨ a = .subClassOf α c (r.equal n))
      (fun a => O a ∨ a = .subClassOf β c (.intersection [r.upper n,r.lower n])) := by
  apply replace v O (fun a => a = .subClassOf α c (r.equal n))
    (fun a => a = .subClassOf β c (.intersection [r.upper n,r.lower n]))
  · simp [FirstEdition.KeyFree]
  · simp [FirstEdition.KeyFree]
  · intro i
    simp [occurs,mentions,namesOfIntersection]
  · intro U W I
    simp [Interpretation.Satisfies,Interpretation.holds,intersection]

/-- A named intersection would give an equivalence axiom. Replacing
the expression here preserves both inclusions. -/
theorem equivalent_intersection :
    Both v (fun a => O a ∨ a = .equivalentClasses α [c,r.equal n])
      (fun a => O a ∨ a = .equivalentClasses β [c,.intersection [r.upper n,r.lower n]]) := by
  apply replace v O (fun a => a = .equivalentClasses α [c,r.equal n])
    (fun a => a = .equivalentClasses β [c,.intersection [r.upper n,r.lower n]])
  · simp [FirstEdition.KeyFree]
  · simp [FirstEdition.KeyFree]
  · intro i
    simp [occurs,mentions,namesOfIntersection]
  · intro U W I
    simp [Interpretation.Satisfies,Interpretation.holds,intersection]

#print axioms zero
#print axioms membership
#print axioms intersection
#print axioms singleton
#print axioms subclass
#print axioms replace
#print axioms split_subclass
#print axioms subclass_intersection
#print axioms equivalent_intersection
end L4Factoidal.OWL.DS.ExactBounds
