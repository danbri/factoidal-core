/-
OWL 2 Direct Semantics, §§2.3–2.5 and Table 9.
https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/#Changes_Since_Recommendation

Isolate the effect of changing ISNAMED to NAMED on a common structural
syntax, vocabulary and datatype map. The ontology arguments are axiom
sets after imports and standardisation apart. No finite domain or unique
name assumption is needed. Only the use of names as individuals counts.
-/
import L4Factoidal.OWL.DirectEditions

namespace L4Factoidal.OWL.DS.FirstEdition
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
variable {O P Q : Ontology}

/-- An individual name in the axiom closure, including declarations. -/
def occurs (O : Ontology) (i : WfIri) : Prop := ∃ a, O a ∧ mentions i a

/-- The named-individual part of the vocabulary requirement. -/
def NamesIn (v : Vocabulary D) (O : Ontology) : Prop :=
  ∀ i, occurs O i → v.individuals (.named i)

/-- A possible replacement for the named-individual components of an
interpretation. Here we can put even unused names in NAMED. -/
private structure Names (Obj : Type) where
  name : WfIri → Obj
  marked : Obj → Prop
  contains : ∀ i, marked (name i)

variable (I : Interpretation v Obj Data) (N : Names Obj)

private def changeNames : Interpretation v Obj Data :=
  { I with named := N.name, isNamed := N.marked, named_mem := fun i _ => N.contains i }

private theorem chain_eq : (changeNames I N).chain = I.chain := by
  funext ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    funext x y
    rw [Interpretation.chain, Interpretation.chain, ih]
    rfl

private theorem range_eq : (changeNames I N).range = I.range := by
  funext r y
  induction r, y using Interpretation.range.induct with
  | case2 rs y ih =>
    rw [Interpretation.range, Interpretation.range]
    exact propext (forall_congr' fun r => forall_congr' fun h => iff_of_eq (ih r h))
  | case3 rs y ih =>
    rw [Interpretation.range, Interpretation.range]
    exact propext (exists_congr fun r => exists_congr fun h => iff_of_eq (ih r h))
  | case4 r y ih => rw [Interpretation.range, Interpretation.range, ih]
  | _ => rw [Interpretation.range, Interpretation.range]; rfl

private theorem dataFillers_eq : (changeNames I N).dataFillers = I.dataFillers := by
  funext x p r y
  rw [Interpretation.dataFillers, Interpretation.dataFillers, range_eq]
  rfl

private theorem individual_eq {a : Individual}
    (fixed : ∀ i, a = .named i → N.name i = I.named i) :
    (changeNames I N).individual a = I.individual a := by
  cases a with
  | named i => exact fixed i rfl
  | anon => rfl

private theorem expr_eq {c : ClassExpr}
    (fixed : ∀ i, inClass i c → N.name i = I.named i) :
    (changeNames I N).expr c = I.expr c := by
  funext x
  induction c, x using Interpretation.expr.induct I with
  | case2 cs x ih =>
    rw [Interpretation.expr, Interpretation.expr]
    refine propext (forall_congr' fun d => forall_congr' fun hd => iff_of_eq (ih d hd ?_))
    exact fun i hi => fixed i (by rw [inClass]; exact ⟨d, hd, hi⟩)
  | case3 cs x ih =>
    rw [Interpretation.expr, Interpretation.expr]
    refine propext (exists_congr fun d => exists_congr fun hd => iff_of_eq (ih d hd ?_))
    exact fun i hi => fixed i (by rw [inClass]; exact ⟨d, hd, hi⟩)
  | case4 c x ih =>
    simp only [inClass] at fixed
    rw [Interpretation.expr, Interpretation.expr, ih fixed]
  | case5 xs x =>
    rw [Interpretation.expr, Interpretation.expr]
    refine propext (exists_congr fun a => and_congr_right fun ha => ?_)
    have eq := individual_eq I N (a := a) (fun i hi => fixed i (by rw [inClass, ← hi]; exact ha))
    rw [eq]
  | case6 p c x ih | case7 p c x ih =>
    simp only [inClass] at fixed
    have eq (y) := ih y fixed
    simp only [Interpretation.expr, eq]
    rfl
  | case8 p a x =>
    simp only [inClass] at fixed
    rw [Interpretation.expr, Interpretation.expr, individual_eq I N fixed]
    rfl
  | case10 k p c x ih | case11 k p c x ih | case12 k p c x ih =>
    have eq (y : Obj) : (∀ d ∈ c, (changeNames I N).expr d y) = (∀ d ∈ c, I.expr d y) := by
      refine propext (forall_congr' fun d => forall_congr' fun hd => iff_of_eq (ih y d hd ?_))
      exact fun i hi => fixed i (by rw [inClass]; exact ⟨d, hd, hi⟩)
    simp only [Interpretation.expr, eq]
    rfl
  | case13 | case14 => rw [Interpretation.expr, Interpretation.expr, range_eq]; rfl
  | case16 | case17 | case18 =>
    rw [Interpretation.expr, Interpretation.expr, dataFillers_eq]
  | _ => rw [Interpretation.expr, Interpretation.expr]; rfl

private theorem disjoint_iff {cs : List ClassExpr}
    (fixed : ∀ c ∈ cs, ∀ i, inClass i c → N.name i = I.named i) :
    (changeNames I N).disjoint cs ↔ I.disjoint cs := by
  unfold Interpretation.disjoint
  refine forall_congr' fun a => forall_congr' fun ha =>
    forall_congr' fun b => forall_congr' fun hb => ?_
  rw [expr_eq I N (fixed a ha), expr_eq I N (fixed b hb)]

private theorem isNamed_eq (fixed : ∀ i, occurs O i → N.name i = I.named i) :
    isNamed (changeNames I N) O = isNamed I O := by
  funext x
  apply propext
  constructor
  · rintro ⟨i, rfl, hi⟩
    exact ⟨i, (fixed i hi).symm, hi⟩
  · rintro ⟨i, rfl, hi⟩
    exact ⟨i, fixed i hi, hi⟩

private theorem holds_iff (fixed : ∀ i, occurs O i → N.name i = I.named i)
    (a : Axiom) (ha : O a) :
    holds (changeNames I N) O a ↔ holds I O a := by
  have eq (i) (hi : mentions i a) := fixed i ⟨a, ha, hi⟩
  cases a with
  | subClassOf =>
    simp only [mentions] at eq
    rw [holds, holds] <;> try (intros; contradiction)
    rw [Interpretation.holds, Interpretation.holds,
      expr_eq I N (fun i h => eq i (.inl h)), expr_eq I N (fun i h => eq i (.inr h))]
  | equivalentClasses _ cs | disjointClasses _ cs | disjointUnion _ _ cs =>
    have same (c) (hc : c ∈ cs) (i) (hi : inClass i c) :=
      eq i (by rw [mentions]; exact ⟨c, hc, hi⟩)
    rw [holds, holds] <;> try (intros; contradiction)
    rw [Interpretation.holds, Interpretation.holds]
    first
      | exact disjoint_iff I N same
      | refine forall_congr' fun x => forall_congr' fun hx =>
          forall_congr' fun y => forall_congr' fun hy => ?_
        rw [expr_eq I N (same x hx), expr_eq I N (same y hy)]
      | apply and_congr _ (disjoint_iff I N same)
        refine forall_congr' fun x => iff_congr Iff.rfl (exists_congr fun c => ?_)
        exact and_congr_right fun h => by rw [expr_eq I N (same c h)]
  | subObjectPropertyOf =>
    rw [holds, holds] <;> try (intros; contradiction)
    rw [Interpretation.holds, Interpretation.holds, chain_eq]
    rfl
  | objectPropertyDomain | objectPropertyRange | dataPropertyDomain =>
    simp only [mentions] at eq
    rw [holds, holds] <;> try (intros; contradiction)
    rw [Interpretation.holds, Interpretation.holds, expr_eq I N eq]
    rfl
  | dataPropertyRange | datatypeDefinition =>
    rw [holds, holds] <;> try (intros; contradiction)
    rw [Interpretation.holds, Interpretation.holds, range_eq]
    rfl
  | hasKey =>
    simp only [mentions] at eq
    rw [holds, holds, expr_eq I N eq, isNamed_eq I N fixed]
    rfl
  | sameIndividual _ xs | differentIndividuals _ xs =>
    have same (x) (hx : x ∈ xs) := individual_eq I N (a := x)
      (fun i h => eq i (by rw [mentions, ← h]; exact hx))
    rw [holds, holds] <;> try (intros; contradiction)
    rw [Interpretation.holds, Interpretation.holds]
    refine forall_congr' fun x => forall_congr' fun hx =>
      forall_congr' fun y => forall_congr' fun hy => ?_
    rw [same x hx, same y hy]
  | classAssertion _ c x =>
    simp only [mentions] at eq
    rw [holds, holds] <;> try (intros; contradiction)
    rw [Interpretation.holds, Interpretation.holds,
      expr_eq I N (c := c) (fun i h => eq i (.inl h)),
      individual_eq I N (a := x) (fun i h => eq i (.inr h))]
  | objectPropertyAssertion _ _ x y | negativeObjectPropertyAssertion _ _ x y =>
    simp only [mentions] at eq
    rw [holds, holds] <;> try (intros; contradiction)
    rw [Interpretation.holds, Interpretation.holds,
      individual_eq I N (a := x) (fun i h => eq i (.inl h)),
      individual_eq I N (a := y) (fun i h => eq i (.inr h))]
    rfl
  | dataPropertyAssertion | negativeDataPropertyAssertion =>
    simp only [mentions] at eq
    rw [holds, holds] <;> try (intros; contradiction)
    rw [Interpretation.holds, Interpretation.holds, individual_eq I N eq]
    rfl
  | _ => rfl

private theorem model_iff (fixed : ∀ i, occurs O i → N.name i = I.named i) :
    Model (changeNames I N) O ↔ Model I O := by
  refine exists_congr fun σ => forall_congr' fun a => forall_congr' fun ha => ?_
  exact holds_iff (I.reassign σ) N fixed a ha

/-- A nonempty set of occurring denotations can absorb every unused
name. With no such denotations we can instead mark one object, since a
key cannot fail on a singleton. -/
private theorem chooseNames (O : Ontology) : ∃ N : Names Obj,
    (∀ i, occurs O i → N.name i = I.named i) ∧
    ((∀ x, N.marked x → isNamed I O x) ∨
      (∀ x y, N.marked x → N.marked y → x = y)) := by
  classical
  by_cases h : ∃ x, isNamed I O x
  · obtain ⟨x, hx⟩ := h
    let name := fun i => if occurs O i then I.named i else x
    have mem (i) : isNamed I O (name i) := by
      dsimp only [name]
      split
      · rename_i hi
        exact ⟨i, rfl, hi⟩
      · exact hx
    exact ⟨⟨name, isNamed I O, mem⟩, fun _ hi => if_pos hi, .inl fun _ hi => hi⟩
  · obtain ⟨x⟩ := I.objNonempty
    exact ⟨⟨fun _ => x, (· = x), fun _ => rfl⟩,
      fun i hi => False.elim (h ⟨_, i, rfl, hi⟩),
      .inr fun _ _ hx hy => hx.trans hy.symm⟩

/-- Model construction. A 2009 model admits a 2012 variant with the
same carriers and unchanged denotations for each name in the premise.
Its 2009 consequences on that signature remain unchanged. The original
2012 NAMED component need not have this property. -/
theorem extend_model (h : Model I P) :
    ∃ J : Interpretation v Obj Data, J.Model P ∧
      (∀ i, occurs P i → J.named i = I.named i) ∧
      ∀ Q, (∀ i, occurs Q i → occurs P i) → (Model J Q ↔ Model I Q) := by
  obtain ⟨N, fixed, restrict⟩ := chooseNames I P
  obtain ⟨σ, sat⟩ := (model_iff I N fixed).mpr h
  refine ⟨changeNames I N, ⟨σ, ?_⟩, fixed,
    fun _ sub => model_iff I N (fun i hi => fixed i (sub i hi))⟩
  intro a ha
  have valid := sat a ha
  cases a with
  | hasKey =>
    intro x y cx nx cy ny common data
    rcases restrict with named | unique
    · have mem (z) (hz : N.marked z) :
          isNamed ((changeNames I N).reassign σ) P z := by
        change isNamed (changeNames I N) P z
        rw [isNamed_eq I N fixed]
        exact named z hz
      refine valid x y cx (mem x nx) cy (mem y ny) ?_ data
      intro p hp
      obtain ⟨z, zx, zy, nz⟩ := common p hp
      exact ⟨z, zx, zy, mem z nz⟩
    · exact unique x y nx ny
  | _ => exact valid


/-- Satisfiability comparison. With in-vocabulary names the two key
clauses give the same consistency answer. The witnesses can differ.
The other requirements on common syntax and datatypes are unchanged. -/
theorem satisfiable_iff (names : NamesIn v O) :
    Satisfiable v O ↔ DS.Satisfiable v O := by
  constructor
  · rintro ⟨o, d, J, model⟩
    obtain ⟨K, hk, _, _⟩ := extend_model J model
    exact ⟨o, d, K, hk⟩
  · rintro ⟨o, d, J, model⟩
    exact ⟨o, d, J, model_of_second J (fun a ha i hi => names i ⟨a, ha, hi⟩) model⟩

/-- Entailment transfer. A 2012 consequence remains a 2009 consequence
when every individual name of the conclusion occurs in the premise.
The conclusion may itself contain keys. -/
theorem entails_of_second (names : NamesIn v Q)
    (sub : ∀ i, occurs Q i → occurs P i)
    (h : DS.Entails v P Q) : Entails v P Q := by
  intro o d J model
  obtain ⟨K, hk, _, preserved⟩ := extend_model J model
  exact (preserved Q sub).mp
    (model_of_second K (fun a ha i hi => names i ⟨a, ha, hi⟩) (h o d K hk))

/-- Entailment transfer. A key-free premise allows new names in the
conclusion, even when the conclusion has keys. -/
theorem entails_of_second_keyFree (names : NamesIn v Q) (free : KeyFree P)
    (h : DS.Entails v P Q) : Entails v P Q := by
  intro o d J model
  exact model_of_second J (fun a ha i hi => names i ⟨a, ha, hi⟩)
    (h o d J ((keyFree_model J free).mp model))

/-- Entailment transfer. A key-free 2009 consequence remains a 2012
consequence. The premise may contain keys. -/
theorem entails_second_of_first (names : NamesIn v P) (free : KeyFree Q)
    (h : Entails v P Q) : DS.Entails v P Q := by
  intro o d J model
  exact (keyFree_model J free).mp
    (h o d J (model_of_second J (fun a ha i hi => names i ⟨a, ha, hi⟩) model))

/-- Entailment comparison on key-free queries without new individual
names. No equivalence for arbitrary queries follows. -/
theorem entails_iff (names : NamesIn v P) (sub : ∀ i, occurs Q i → occurs P i)
    (free : KeyFree Q) : Entails v P Q ↔ DS.Entails v P Q :=
  ⟨entails_second_of_first names free,
    entails_of_second (fun i hi => names i (sub i hi)) sub⟩

#print axioms extend_model
#print axioms satisfiable_iff
#print axioms entails_of_second
#print axioms entails_of_second_keyFree
#print axioms entails_second_of_first
#print axioms entails_iff

end L4Factoidal.OWL.DS.FirstEdition
