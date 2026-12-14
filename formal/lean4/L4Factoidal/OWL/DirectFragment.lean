/-
OWL 2 Direct Semantics §§2.2–2.5, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Relation between the named object fragment (DirectSpec) and the
semantics of structural axioms. The inputs are logical axiom closures.
IRIs have already been resolved. The results apply to the semantic
clauses. Parsing, structural arities and the OWL 2 DL restrictions on
simple roles are separate judgements.
-/
import L4Factoidal.OWL.DirectSpec
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.DirectScope

namespace L4Factoidal.OWL.DS

open L4Factoidal.RDF
open Struct (ClassExpr)

/-- Resolve the three sorts of ordinary names separately. The same
IRI may be used as a class and as an individual. -/
structure Encoding where
  className : String → WfIri
  property : Role → WfIri
  person : Ind → WfIri

namespace Encoding

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
variable (E : Encoding)

/-- Table 4. The two distinguished classes have their own constructors
in the fragment. Each role denotes a named object property. -/
def expr : Concept → ClassExpr
  | .atom a => .cls (E.className a)
  | .top => .cls thing
  | .bot => .cls nothing
  | .neg c => .complement (expr c)
  | .conj c d => .intersection [expr c, expr d]
  | .disj c d => .union [expr c, expr d]
  | .all r c => .allValuesFrom (.prop (E.property r)) (expr c)
  | .ex r c => .someValuesFrom (.prop (E.property r)) (expr c)
  | .atLeast n r => .minCard n (.prop (E.property r)) none
  | .atMost n r => .maxCard n (.prop (E.property r)) none
  | .atLeastQ n r c => .minCard n (.prop (E.property r)) (some (expr c))
  | .atMostQ n r c => .maxCard n (.prop (E.property r)) (some (expr c))

/-- Tables 5, 6 and 10. Disjointness is inclusion in a complement.
Equality is membership in a singleton, inequality in its complement.
These forms also give the intended meaning when a fragment axiom
uses the same operand twice. -/
def axiomOf : Direct.Axiom → Struct.Axiom
  | .subClass c d => .subClassOf [] (E.expr c) (E.expr d)
  | .equivalent c d => .equivalentClasses [] [E.expr c, E.expr d]
  | .disjoint c d => .subClassOf [] (E.expr c) (.complement (E.expr d))
  | .subProperty r s =>
    .subObjectPropertyOf [] (.single (.prop (E.property r))) (.prop (E.property s))
  | .inverse r s => .inverseObjectProperties [] (.prop (E.property r)) (.prop (E.property s))
  | .transitive r => .objectPropertyCharacteristic [] .transitive (.prop (E.property r))
  | .classAssertion i c => .classAssertion [] (E.expr c) (.named (E.person i))
  | .propertyAssertion r i j =>
    .objectPropertyAssertion [] (.prop (E.property r)) (.named (E.person i)) (.named (E.person j))
  | .same i j => .classAssertion [] (.oneOf [.named (E.person j)]) (.named (E.person i))
  | .different i j =>
    .classAssertion [] (.complement (.oneOf [.named (E.person j)])) (.named (E.person i))

/-- The set image of a logical ontology. -/
def ontology (O : Direct.Ontology) : DS.Ontology :=
  fun a => ∃ b, O b ∧ E.axiomOf b = a

/-- A vocabulary for all images of this encoding over an arbitrary
datatype map. Logical symbols in the object fragment do not refer
to any data ranges or literals. -/
def vocabulary (D : DatatypeMap V) : Vocabulary D where
  classes c := c = thing ∨ c = nothing ∨ ∃ a, E.className a = c
  objects p := p = topObject ∨ p = bottomObject ∨ ∃ r, E.property r = p
  data p := p = topData ∨ p = bottomData
  individuals i := ∃ a, i = .named (E.person a)
  datatypes t := t = rdfsLiteral ∨ D.names t
  hasThing := .inl rfl
  hasNothing := .inr (.inl rfl)
  hasTopObject := .inl rfl
  hasBottomObject := .inr (.inl rfl)
  hasTopData := .inl rfl
  hasBottomData := .inr rfl
  hasLiteral := .inl rfl
  hasNames ht := .inr ht

theorem expr_scope (D : DatatypeMap V) (c : Concept) : Scope.expr (E.vocabulary D) (E.expr c) := by
  have roles (p : Role) : Scope.prop (E.vocabulary D) (.prop (E.property p)) :=
    .inr (.inr ⟨p, rfl⟩)
  induction c with
  | atom a =>
    rw [expr, Scope.expr]
    exact .inr (.inr ⟨a, rfl⟩)
  | top => rw [expr, Scope.expr]; exact (E.vocabulary D).hasThing
  | bot => rw [expr, Scope.expr]; exact (E.vocabulary D).hasNothing
  | neg _ h => simpa only [expr, Scope.expr] using h
  | conj _ _ h k | disj _ _ h k => simp [expr, Scope.expr, h, k]
  | ex _ _ h | all _ _ h | atLeastQ _ _ _ h | atMostQ _ _ _ h =>
    simp [expr, Scope.expr, roles, h]
  | atLeast | atMost => simp [expr, Scope.expr, roles]

theorem ontology_scope (D : DatatypeMap V) (O : Direct.Ontology) :
    ∀ a, E.ontology O a → Scope.axiom (E.vocabulary D) a := by
  have roles (p : Role) : Scope.prop (E.vocabulary D) (.prop (E.property p)) :=
    .inr (.inr ⟨p, rfl⟩)
  have people (a : Ind) : (E.vocabulary D).individuals (.named (E.person a)) := ⟨a, rfl⟩
  rintro _ ⟨b, _, rfl⟩
  cases b <;> simp [axiomOf, Scope.axiom, Scope.expr, expr_scope, roles, people]

variable (I : Interpretation v Obj Data)

/-- Restriction retains the whole object domain. -/
def reduct : Interp Obj where
  concept c := I.cls (E.className c)
  role p := I.obj (E.property p)

def assignment : Ind → Obj := fun i => I.named (E.person i)

/-- Every class extension agrees, including on infinite domains. -/
theorem expr_iff (c : Concept) (x : Obj) :
    I.expr (E.expr c) x ↔ Direct.extension (E.reduct I) c x := by
  induction c generalizing x with
  | top => simp [expr, Interpretation.expr, Direct.extension, I.thing]
  | bot => simp [expr, Interpretation.expr, Direct.extension, I.nothing]
  | atom => simp [expr, Interpretation.expr, Direct.extension, reduct]
  | atLeast | atMost => simp [expr, Interpretation.expr, Direct.extension, Interpretation.op, reduct]
  | atLeastQ _ _ c ih | atMostQ _ _ c ih =>
    simp [expr, Interpretation.expr, Direct.extension, Interpretation.op, ih, reduct]
  | neg c ih | all _ c ih | ex _ c ih =>
    simp only [expr, Interpretation.expr, Direct.extension, ih]
    <;> rfl
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ =>
    simp [expr, Interpretation.expr, Direct.extension, ih₁, ih₂]

private theorem equiv_two (a b : ClassExpr) :
    (∀ c ∈ [a, b], ∀ d ∈ [a, b], ∀ x, I.expr c x ↔ I.expr d x) ↔
      (∀ x, I.expr a x ↔ I.expr b x) := by
  constructor
  · exact fun h => h a (by simp) b (by simp)
  · intro h c hc d hd x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp [h]

/-- Every fragment axiom agrees with its structural translation. -/
theorem holds_iff (a : Direct.Axiom) :
    I.holds (E.axiomOf a) ↔ Direct.holds (E.reduct I) (E.assignment I) a := by
  cases a with
  | subClass | classAssertion =>
    simp only [axiomOf, Interpretation.holds, Direct.holds, expr_iff]
    <;> rfl
  | equivalent =>
    simp only [axiomOf, Interpretation.holds, Direct.holds, equiv_two, expr_iff]
  | disjoint =>
    simp only [axiomOf, Interpretation.holds, Interpretation.expr, Direct.holds, expr_iff,
      not_and]
  | subProperty =>
    simp only [axiomOf, Interpretation.holds_sub_single, Direct.holds]
    <;> rfl
  | inverse | transitive | propertyAssertion => rfl
  | same | different =>
    simp [axiomOf, Interpretation.holds, Direct.holds, Interpretation.expr,
      Interpretation.individual, assignment, eq_comm]

theorem satisfies_iff (O : Direct.Ontology) :
    I.Satisfies (E.ontology O) ↔ Direct.Model (E.reduct I) (E.assignment I) O := by
  constructor
  · exact fun h a ha => (E.holds_iff I a).mp (h _ ⟨a, ha, rfl⟩)
  · rintro h _ ⟨a, ha, rfl⟩
    exact (E.holds_iff I a).mpr (h a ha)

/-- The translation uses only named individuals. The existential
assignment of anonymous individuals in §2.4 cannot affect its truth. -/
theorem model_iff (O : Direct.Ontology) :
    I.Model (E.ontology O) ↔ Direct.Model (E.reduct I) (E.assignment I) O := by
  constructor
  · rintro ⟨σ, h⟩
    exact (E.satisfies_iff (I.reassign σ) O).mp h
  · exact fun h => ⟨I.anonymous, (E.satisfies_iff I O).mpr h⟩

/-- The three tables of names are injective within their respective
sorts. A fragment symbol for an ordinary class or property must avoid
the two reserved interpretations in its sort. -/
structure Faithful : Prop where
  classes : ∀ {a b}, E.className a = E.className b → a = b
  properties : ∀ {a b}, E.property a = E.property b → a = b
  persons : ∀ {a b}, E.person a = E.person b → a = b
  ordinaryClass : ∀ a, E.className a ≠ thing ∧ E.className a ≠ nothing
  ordinaryProperty : ∀ p, E.property p ≠ topObject ∧ E.property p ≠ bottomObject

private noncomputable def nameOf (i : WfIri) : Ind := by
  classical
  exact if h : ∃ n, E.person n = i then Classical.choose h else ""

private theorem nameOf_person (h : E.Faithful) (a : Ind) :
    E.nameOf (E.person a) = a := by
  have present : ∃ n, E.person n = E.person a := ⟨a, rfl⟩
  rw [nameOf, dif_pos present]
  exact h.persons (Classical.choose_spec present)

/-- Extend a fragment interpretation on the same object domain.
An optional value supplies a nonempty data domain even if the datatype
map contains no values. Every object may belong to NAMED. Choosing the
entire domain for this set imposes no condition on the fragment. -/
noncomputable def extend (h : E.Faithful) (v : Vocabulary D)
    (J : Interp Obj) (σ : Ind → Obj) : Interpretation v Obj (Option V) where
  objNonempty := Direct.domain_nonempty σ
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c x := c = thing ∨ ∃ a, E.className a = c ∧ J.concept a x
  obj p x y := p = topObject ∨ ∃ r, E.property r = p ∧ J.role r x y
  dp p _ _ := p = topData
  named i := σ (E.nameOf i)
  anonymous := σ
  datatype t y := t = rdfsLiteral ∨ ∃ a, D.space t a ∧ some a = y
  isNamed _ := True
  thing _ := .inl rfl
  nothing _ := by
    rintro (eq | ⟨a, eq, _⟩)
    · exact (by decide : DS.nothing ≠ DS.thing) eq
    · exact (h.ordinaryClass a).2 eq
  topObject _ _ := .inl rfl
  bottomObject _ _ := by
    rintro (eq | ⟨p, eq, _⟩)
    · exact (by decide : DS.bottomObject ≠ DS.topObject) eq
    · exact (h.ordinaryProperty p).2 eq
  topData _ _ := rfl
  bottomData _ _ := by decide
  literalTop _ := .inl rfl
  agrees t ht _ := by
    have hn : t ≠ rdfsLiteral := fun e => D.excludesLiteral (e ▸ ht)
    simp [hn]
  named_mem _ _ := trivial

theorem reduct_extend (h : E.Faithful) (v : Vocabulary D)
    (J : Interp Obj) (σ : Ind → Obj) :
    E.reduct (E.extend h v J σ) = J := by
  have classEq : ∀ a, (E.extend h v J σ).cls (E.className a) = J.concept a := by
    intro a
    funext x
    apply propext
    constructor
    · rintro (eq | ⟨b, eq, hb⟩)
      · exact False.elim ((h.ordinaryClass a).1 eq)
      · exact h.classes eq ▸ hb
    · exact fun ha => .inr ⟨a, rfl, ha⟩
  have propEq : ∀ p, (E.extend h v J σ).obj (E.property p) = J.role p := by
    intro p
    funext x y
    apply propext
    constructor
    · rintro (eq | ⟨q, eq, hq⟩)
      · exact False.elim ((h.ordinaryProperty p).1 eq)
      · exact h.properties eq ▸ hq
    · exact fun hp => .inr ⟨p, rfl, hp⟩
  exact congr (congrArg Interp.mk (funext classEq)) (funext propEq)

theorem assignment_extend (h : E.Faithful) (v : Vocabulary D)
    (J : Interp Obj) (σ : Ind → Obj) :
    E.assignment (E.extend h v J σ) = σ :=
  funext fun a => congrArg σ (E.nameOf_person h a)

/-- Every fragment interpretation extends to the semantics over D
while preserving and reflecting each translated model judgement. -/
theorem extend_model_iff (h : E.Faithful) (v : Vocabulary D)
    (J : Interp Obj) (σ : Ind → Obj) (O : Direct.Ontology) :
    (E.extend h v J σ).Model (E.ontology O) ↔ Direct.Model J σ O := by
  rw [model_iff, reduct_extend, assignment_extend]

/-- Satisfiability is preserved and reflected. The ontology can be
infinite. The data domain is quantified independently. -/
theorem satisfiable_iff (h : E.Faithful) (v : Vocabulary D) (O : Direct.Ontology) :
    DS.Satisfiable v (E.ontology O) ↔ Direct.Satisfiable O := by
  constructor
  · rintro ⟨δ, _, K, model⟩
    exact ⟨δ, E.reduct K, E.assignment K, (E.model_iff K O).mp model⟩
  · rintro ⟨δ, J, σ, model⟩
    exact ⟨δ, Option V, E.extend h v J σ, (E.extend_model_iff h v J σ O).mpr model⟩

/-- The same encoding is used for premise and conclusion. -/
theorem entails_iff (h : E.Faithful) (v : Vocabulary D)
    (P Q : Direct.Ontology) :
    DS.Entails v (E.ontology P) (E.ontology Q) ↔ Direct.Entails P Q := by
  constructor
  · intro ent δ J σ hp
    exact (E.extend_model_iff h v J σ Q).mp (ent _ _ (E.extend h v J σ)
      ((E.extend_model_iff h v J σ P).mpr hp))
  · intro ent δ _ K hp
    exact (E.model_iff K Q).mpr (ent δ (E.reduct K) (E.assignment K) ((E.model_iff K P).mp hp))

/-- The logical vocabulary can be generated before the fragment
ontology is given. Each translated axiom falls within its scope. -/
def context {standard : DatatypeMap V} (agree : D.AgreesWith standard) : Context standard :=
  ⟨D, agree, E.vocabulary D⟩

variable {standard : DatatypeMap V} (agree : D.AgreesWith standard)

def theory (O : Direct.Ontology) : (E.context agree).Theory :=
  ⟨E.ontology O, E.ontology_scope D O⟩

theorem consistent_iff (h : E.Faithful) (P : Direct.Ontology) :
    (E.context agree).Consistent (E.theory agree P) ↔ Direct.Satisfiable P :=
  E.satisfiable_iff h (E.vocabulary D) P

theorem consequence_iff (h : E.Faithful) (P Q : Direct.Ontology) :
    (E.context agree).Consequence (E.theory agree P) (E.theory agree Q) ↔ Direct.Entails P Q :=
  E.entails_iff h (E.vocabulary D) P Q

#print axioms ontology_scope
#print axioms expr_iff
#print axioms holds_iff
#print axioms model_iff
#print axioms extend_model_iff
#print axioms satisfiable_iff
#print axioms entails_iff
#print axioms consistent_iff
#print axioms consequence_iff

end Encoding
end L4Factoidal.OWL.DS
