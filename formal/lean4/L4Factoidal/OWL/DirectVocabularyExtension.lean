/-
OWL 2 Direct Semantics, §§2.1–2.5, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A change of vocabulary over one fixed datatype map. The source and
target share both semantic domains. The result concerns logical truth
on scoped structural input. IRI validity, declarations, imports and
DL typing have their own conditions. No change to the datatype map
or its value spaces is asserted here.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.StructuralConditions
import L4Factoidal.OWL.DirectTestInputs

namespace L4Factoidal.OWL.DS.VocabularyExtension
open L4Factoidal.RDF Struct Interpretation

variable {V Obj Data : Type} {D : DatatypeMap V} {u v w : Vocabulary D}
  {P Q : Ontology}

/-- Logical coverage of an axiom closure after resolving imports and
standardising the anonymous individuals apart. -/
def Scoped (v : Vocabulary D) (O : Ontology) : Prop :=
  ∀ a, O a → Scope.axiom v a

/-- Compare interpretations on the symbols of u. The individual
condition is typed, so using the same IRI as a class, a property or
a datatype does not constrain its value as a named individual. -/
structure Agree (u : Vocabulary D) (I : Interpretation v Obj Data)
    (J : Interpretation w Obj Data) : Prop where
  individual : ∀ i, u.individuals i → J.individual i = I.individual i
  expr : ∀ c, Scope.expr u c → J.expr c = I.expr c
  holds : ∀ σ a, Scope.axiom u a → ((J.reassign σ).holds a ↔ (I.reassign σ).holds a)

theorem Agree.model {I : Interpretation v Obj Data} {J : Interpretation w Obj Data}
    (h : Agree u I J) (scope : Scoped u P) : J.Model P ↔ I.Model P :=
  exists_congr fun σ => forall_congr' fun a =>
    forall_congr' fun ha => h.holds σ a (scope a ha)

/-! ## Naming the extra individuals -/

/-- All the new names may have one value. If NAMED was already
nonempty, preserving it exactly protects key violations as well
as key satisfaction. Otherwise a singleton cannot violate any key. -/
private structure Selection (u : Vocabulary D) (I : Interpretation v Obj Data) where
  name : WfIri → Obj
  mark : Obj → Prop
  marked : ∀ i, mark (name i)
  fixed : ∀ i, u.individuals (.named i) → name i = I.named i
  keys : mark = I.isNamed ∨
    ((∀ x, ¬ I.isNamed x) ∧ ∀ x y, mark x → mark y → x = y)

private theorem select (I : Interpretation v Obj Data) : Nonempty (Selection v I) := by
  classical
  by_cases h : ∃ x, I.isNamed x
  · obtain ⟨x,hx⟩ := h
    refine ⟨⟨fun i => if v.individuals (.named i) then I.named i else x,
      I.isNamed,?_,fun _ hi => if_pos hi,.inl rfl⟩⟩
    intro i
    split
    · exact I.named_mem _ (by assumption)
    · exact hx
  · obtain ⟨x⟩ := I.objNonempty
    exact ⟨⟨fun _ => x,(· = x),fun _ => rfl,
      fun i hi => (h ⟨_,I.named_mem i hi⟩).elim,
      .inr ⟨fun y hy => h ⟨y,hy⟩,fun _ _ a b => a.trans b.symm⟩⟩⟩

variable (w : Vocabulary D) (I : Interpretation v Obj Data)
  (N : Selection u I) (σ : String → Obj)

private def change : Interpretation w Obj Data :=
  { I with named := N.name, anonymous := σ, isNamed := N.mark, named_mem := fun i _ => N.marked i }

/-! ## Truth with the anonymous assignment held fixed -/

private theorem chain_eq : (change w I N σ).chain = (I.reassign σ).chain := by
  funext ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    funext x y
    rw [chain,chain,ih]
    rfl

private theorem range_eq : (change w I N σ).range = (I.reassign σ).range := by
  funext r y
  induction r,y using Interpretation.range.induct with
  | case2 rs y ih =>
    rw [range,range]
    exact propext (forall_congr' fun r => forall_congr' fun h => iff_of_eq (ih r h))
  | case3 rs y ih =>
    rw [range,range]
    exact propext (exists_congr fun r => exists_congr fun h => iff_of_eq (ih r h))
  | case4 r y ih => rw [range,range,ih]
  | _ => rw [range,range]; rfl

private theorem dataFillers_eq :
    (change w I N σ).dataFillers = (I.reassign σ).dataFillers := by
  funext x p r y
  rw [dataFillers,dataFillers,range_eq]
  rfl

private theorem individual_eq {i : Individual} (hi : u.individuals i) :
    (change w I N σ).individual i = (I.reassign σ).individual i := by
  cases i with
  | named => exact N.fixed _ hi
  | anon => rfl

private theorem expr_eq {c : ClassExpr} (hc : Scope.expr u c) :
    (change w I N σ).expr c = (I.reassign σ).expr c := by
  funext x
  induction c,x using Interpretation.expr.induct I with
  | case2 cs x ih =>
    rw [Scope.expr] at hc
    rw [expr,expr]
    exact propext (forall_congr' fun d => forall_congr' fun h => iff_of_eq (ih d h (hc d h)))
  | case3 cs x ih =>
    rw [Scope.expr] at hc
    rw [expr,expr]
    exact propext (exists_congr fun d => exists_congr fun h => iff_of_eq (ih d h (hc d h)))
  | case4 c x ih =>
    rw [Scope.expr] at hc
    rw [expr,expr,ih hc]
  | case5 is x =>
    rw [Scope.expr] at hc
    rw [expr,expr]
    refine propext (exists_congr fun i => and_congr_right fun h => ?_)
    rw [individual_eq w I N σ (hc i h)]
  | case6 p c x ih | case7 p c x ih =>
    rw [Scope.expr] at hc
    have eq (y : Obj) := ih y hc.2
    simp only [expr,eq]
    rfl
  | case8 p i x =>
    rw [Scope.expr] at hc
    rw [expr,expr,individual_eq w I N σ hc.2]
    rfl
  | case10 n p c x ih | case11 n p c x ih | case12 n p c x ih =>
    rw [Scope.expr] at hc
    have eq (y : Obj) : (∀ d ∈ c, (change w I N σ).expr d y) =
        (∀ d ∈ c, (I.reassign σ).expr d y) :=
      propext (forall_congr' fun d => forall_congr' fun h => iff_of_eq (ih y d h (hc.2 d h)))
    simp only [expr,eq]
    rfl
  | case13 | case14 => rw [expr,expr,range_eq]; rfl
  | case16 | case17 | case18 => rw [expr,expr,dataFillers_eq]
  | _ => rw [expr,expr]; rfl

private theorem disjoint_iff {cs : List ClassExpr} (hc : ∀ c ∈ cs, Scope.expr u c) :
    (change w I N σ).disjoint cs ↔ (I.reassign σ).disjoint cs := by
  unfold disjoint
  refine forall_congr' fun a => forall_congr' fun ha =>
    forall_congr' fun b => forall_congr' fun hb => ?_
  rw [expr_eq w I N σ (hc a ha),expr_eq w I N σ (hc b hb)]

private theorem key_iff {c : ClassExpr} (hc : Scope.expr u c)
    (ps : List ObjPropExpr) (ds : List WfIri) :
    (change w I N σ).key c ps ds ↔ (I.reassign σ).key c ps ds := by
  rcases N.keys with same | ⟨empty,single⟩
  · have marked : (change w I N σ).isNamed = (I.reassign σ).isNamed := same
    rw [key,key,expr_eq w I N σ hc,marked]
    rfl
  · constructor
    · exact fun _ x _ _ hx => (empty x hx).elim
    · exact fun _ x y _ hx _ hy _ _ => single x y hx hy

private theorem holds_iff {a : Axiom} (ha : Scope.axiom u a) :
    (change w I N σ).holds a ↔ (I.reassign σ).holds a := by
  cases a with
  | subClassOf =>
    rw [Scope.axiom] at ha
    rw [holds,holds,expr_eq w I N σ ha.1,expr_eq w I N σ ha.2]
  | equivalentClasses =>
    rw [Scope.axiom] at ha
    rw [holds,holds]
    refine forall_congr' fun a => forall_congr' fun hx =>
      forall_congr' fun b => forall_congr' fun hy => ?_
    rw [expr_eq w I N σ (ha a hx),expr_eq w I N σ (ha b hy)]
  | disjointClasses =>
    rw [Scope.axiom] at ha
    exact disjoint_iff w I N σ ha
  | disjointUnion =>
    rw [Scope.axiom] at ha
    rw [holds,holds]
    apply and_congr _ (disjoint_iff w I N σ ha.2)
    refine forall_congr' fun x => iff_congr Iff.rfl (exists_congr fun a => ?_)
    exact and_congr_right fun h => by rw [expr_eq w I N σ (ha.2 a h)]
  | subObjectPropertyOf =>
    rw [holds,holds,chain_eq]
    rfl
  | objectPropertyDomain | objectPropertyRange | dataPropertyDomain =>
    rw [Scope.axiom] at ha
    rw [holds,holds,expr_eq w I N σ ha.2]
    rfl
  | dataPropertyRange | datatypeDefinition =>
    rw [holds,holds,range_eq]
    rfl
  | hasKey =>
    rw [Scope.axiom] at ha
    exact key_iff w I N σ ha.1 _ _
  | sameIndividual | differentIndividuals =>
    rw [Scope.axiom] at ha
    rw [holds,holds]
    refine forall_congr' fun a => forall_congr' fun hx =>
      forall_congr' fun b => forall_congr' fun hy => ?_
    rw [individual_eq w I N σ (ha a hx),individual_eq w I N σ (ha b hy)]
  | classAssertion =>
    rw [Scope.axiom] at ha
    rw [holds,holds,expr_eq w I N σ ha.1,individual_eq w I N σ ha.2]
  | objectPropertyAssertion | negativeObjectPropertyAssertion =>
    rw [Scope.axiom] at ha
    rw [holds,holds,individual_eq w I N σ ha.2.1,individual_eq w I N σ ha.2.2]
    rfl
  | dataPropertyAssertion | negativeDataPropertyAssertion =>
    rw [Scope.axiom] at ha
    rw [holds,holds,individual_eq w I N σ ha.2.1]
    rfl
  | _ => rfl

private theorem agree : Agree u I (change w I N I.anonymous) :=
  ⟨fun _ h => individual_eq w I N I.anonymous h,fun _ h => expr_eq w I N I.anonymous h,
   fun τ _ h => holds_iff w I N τ h⟩

/-- Preserve the old logical vocabulary in the total interpretation
functions. Only evaluate target queries whose occurrences are also
covered by the target vocabulary. -/
theorem transfer (I : Interpretation v Obj Data) (w : Vocabulary D) :
    ∃ J : Interpretation w Obj Data, Agree v I J := by
  obtain ⟨n⟩ := select I
  exact ⟨_,agree w I n⟩

theorem restrict (I : Interpretation (DL.allNames D) Obj Data) (v : Vocabulary D) :
    ∃ J : Interpretation v Obj Data, Agree v I J := by
  let n : Selection v I := ⟨I.named,I.isNamed,fun i => I.named_mem i trivial,fun _ _ => rfl,.inl rfl⟩
  exact ⟨_,agree v I n⟩

/-! ## Inference problems

The larger vocabulary need not be a well-formed document signature.
It supplies total functions for computing logical truth. Scope, even
for a name used only in the conclusion, is checked in the smaller
vocabulary. No symbol is added to the input ontology. -/

variable {w : Vocabulary D}

theorem allNames_satisfiable (scope : Scoped v P) :
    Satisfiable (DL.allNames D) P ↔ Satisfiable v P := by
  constructor
  · rintro ⟨_,_,i,m⟩
    obtain ⟨j,h⟩ := restrict i v
    exact ⟨_,_,j,(h.model scope).mpr m⟩
  · rintro ⟨_,_,i,m⟩
    obtain ⟨j,h⟩ := transfer i (DL.allNames D)
    exact ⟨_,_,j,(h.model scope).mpr m⟩

theorem allNames_entails (hp : Scoped v P) (hq : Scoped v Q) :
    Entails (DL.allNames D) P Q ↔ Entails v P Q := by
  constructor
  · intro ent _ _ i m
    obtain ⟨j,h⟩ := transfer i (DL.allNames D)
    exact (h.model hq).mp (ent _ _ j ((h.model hp).mpr m))
  · intro ent _ _ i m
    obtain ⟨j,h⟩ := restrict i v
    exact (h.model hq).mp (ent _ _ j ((h.model hp).mpr m))

/-- In particular, preserving the truth of every possible anonymous
assignment preserves a failure of entailment on the same carriers.
The conclusion may itself contain keys. -/
theorem allNames_countermodel (Obj Data : Type) (hp : Scoped v P) (hq : Scoped v Q) :
    (∃ i : Interpretation (DL.allNames D) Obj Data, i.Model P ∧ ¬ i.Model Q) ↔
    ∃ i : Interpretation v Obj Data, i.Model P ∧ ¬ i.Model Q := by
  constructor
  · rintro ⟨i,m,bad⟩
    obtain ⟨j,h⟩ := restrict i v
    exact ⟨j,(h.model hp).mpr m,fun q => bad ((h.model hq).mp q)⟩
  · rintro ⟨i,m,bad⟩
    obtain ⟨j,h⟩ := transfer i (DL.allNames D)
    exact ⟨j,(h.model hp).mpr m,fun q => bad ((h.model hq).mp q)⟩

theorem satisfiable_iff (hv : Scoped v P) (hw : Scoped w P) :
    Satisfiable v P ↔ Satisfiable w P :=
  (allNames_satisfiable hv).symm.trans (allNames_satisfiable hw)

theorem entails_iff (vp : Scoped v P) (vq : Scoped v Q) (wp : Scoped w P) (wq : Scoped w Q) :
    Entails v P Q ↔ Entails w P Q :=
  (allNames_entails vp vq).symm.trans (allNames_entails wp wq)

theorem countermodel_iff (Obj Data : Type)
    (vp : Scoped v P) (vq : Scoped v Q) (wp : Scoped w P) (wq : Scoped w Q) :
    (∃ i : Interpretation v Obj Data, i.Model P ∧ ¬ i.Model Q) ↔
    ∃ i : Interpretation w Obj Data, i.Model P ∧ ¬ i.Model Q :=
  (allNames_countermodel Obj Data vp vq).symm.trans (allNames_countermodel Obj Data wp wq)

theorem allNames_classSatisfiable {c : ClassExpr} (hp : Scoped v P) (hc : Scope.expr v c) :
    ClassSatisfiable (DL.allNames D) P c ↔ ClassSatisfiable v P c := by
  constructor
  · rintro ⟨_,_,i,m,x,hx⟩
    obtain ⟨j,h⟩ := restrict i v
    exact ⟨_,_,j,(h.model hp).mpr m,x,by rw [h.expr c hc]; exact hx⟩
  · rintro ⟨_,_,i,m,x,hx⟩
    obtain ⟨j,h⟩ := transfer i (DL.allNames D)
    exact ⟨_,_,j,(h.model hp).mpr m,x,by rw [h.expr c hc]; exact hx⟩

theorem allNames_subsumed {c d : ClassExpr} (hp : Scoped v P)
    (hc : Scope.expr v c) (hd : Scope.expr v d) :
    Subsumed (DL.allNames D) P c d ↔ Subsumed v P c d := by
  constructor
  · intro sub _ _ i m
    obtain ⟨j,h⟩ := transfer i (DL.allNames D)
    rw [← h.expr c hc,← h.expr d hd]
    exact sub _ _ j ((h.model hp).mpr m)
  · intro sub _ _ i m
    obtain ⟨j,h⟩ := restrict i v
    rw [← h.expr c hc,← h.expr d hd]
    exact sub _ _ j ((h.model hp).mpr m)

theorem allNames_isInstance {i : WfIri} {c : ClassExpr}
    (hp : Scoped v P) (hi : v.individuals (.named i)) (hc : Scope.expr v c) :
    IsInstance (DL.allNames D) P i c ↔ IsInstance v P i c := by
  constructor
  · intro inst _ _ x m
    obtain ⟨y,h⟩ := transfer x (DL.allNames D)
    change x.expr c (x.individual (.named i))
    rw [← h.expr c hc,← h.individual _ hi]
    exact inst _ _ y ((h.model hp).mpr m)
  · intro inst _ _ x m
    obtain ⟨y,h⟩ := restrict x v
    change x.expr c (x.individual (.named i))
    rw [← h.expr c hc,← h.individual _ hi]
    exact inst _ _ y ((h.model hp).mpr m)

#print axioms transfer
#print axioms restrict
#print axioms Agree.model
#print axioms satisfiable_iff
#print axioms entails_iff
#print axioms countermodel_iff
#print axioms allNames_classSatisfiable
#print axioms allNames_subsumed
#print axioms allNames_isInstance
end L4Factoidal.OWL.DS.VocabularyExtension

namespace L4Factoidal.OWL.Conformance.Task
open Profiles.Identification DS.VocabularyExtension

variable {V : Type} {D : DS.DatatypeMap V} {v w : DS.Vocabulary D}

/-- OWL 2 Conformance §§3.1.2 and 3.2.1–3.2.3. The task determines
the required documents. This also preserves the separate consistency
conditions on both sides of positive and negative entailment tests. -/
theorem validReading_allNames (t : Task) {input : Purpose → DS.Ontology}
    (scope : ∀ r, t.uses r → Scoped v (input r)) :
    ValidReading (Struct.DL.allNames D) t input ↔ ValidReading v t input := by
  have prem := scope .premise (.inl rfl)
  have other := scope (t.goal.getD .premise) (by cases t <;> simp [uses,goal])
  simp only [ValidReading,allNames_satisfiable prem,allNames_satisfiable other,
    allNames_entails prem other]

theorem validReading_vocabulary (t : Task) {input : Purpose → DS.Ontology}
    (sv : ∀ r, t.uses r → Scoped v (input r))
    (sw : ∀ r, t.uses r → Scoped w (input r)) :
    ValidReading v t input ↔ ValidReading w t input :=
  (validReading_allNames t sv).symm.trans (validReading_allNames t sw)

#print axioms validReading_allNames
#print axioms validReading_vocabulary
end L4Factoidal.OWL.Conformance.Task
