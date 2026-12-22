/-
A sufficient disjointness test for OWL 2 Direct Semantics (2012),
Tables 4, 5 and 7, under the string datatype laws.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A hypothetical common member must satisfy both data value requirements.
It inherits an upper bound on the same property if either class has it,
including via a direct superclass. Each pair of named classes needs its
own evidence. A false result leaves entailment open.
-/
import L4Factoidal.OWL.DirectDataUniqueness
import L4Factoidal.OWL.StringSemantics

namespace L4Factoidal.OWL.StringDisjointCheck
open L4Factoidal.RDF Struct DS.Strings

private inductive Fact where
  | value (a p : WfIri) (s : String)
  | sub (a b : WfIri)
  | bound (a p : WfIri)
  | functional (p : WfIri)

-- Reconstruct the entire literal. The same untagged string can have
-- two lexical forms, and the text itself may end with an at sign.
private def textOf (l : WfLiteral) : String :=
  if l.val.datatype = xsdString then l.val.lexicalForm
  else (l.val.lexicalForm.dropSuffix "@").toString

private def read : Axiom → Option Fact
  | .subClassOf _ (.cls a) (.dataHasValue p l) =>
    let s := textOf l
    if Text s ∧ (l = plain s ∨ l = Literal.string s) then some (.value a p s) else none
  | .subClassOf _ (.cls a) (.cls b) => some (.sub a b)
  | .subClassOf _ (.cls a) (.dataMaxCard 1 p none)
  | .subClassOf _ (.cls a) (.dataExactCard 1 p none) => some (.bound a p)
  | .functionalDataProperty _ p => some (.functional p)
  | _ => none

private def requirements (fs : List Fact) (a : WfIri) : List (WfIri × String) :=
  fs.filterMap fun
    | .value b p s => if a = b then some (p,s) else none
    | _ => none

private def below (fs : List Fact) (a b : WfIri) : Bool :=
  a == b || fs.any fun
    | .sub c d => a == c && b == d
    | _ => false

private def bounded (fs : List Fact) (a b p : WfIri) : Bool :=
  fs.any fun
    | .functional q => p == q
    | .bound c q => p == q && (below fs a c || below fs b c)
    | _ => false

private def pair (fs : List Fact) : ClassExpr → ClassExpr → Bool
  | .cls a, .cls b => a == b || (requirements fs a).any fun (p,s) =>
    (requirements fs b).any fun (q,t) => p == q && s != t && bounded fs a b p
  | _, _ => false

private def goal (fs : List Fact) : Axiom → Bool
  | .disjointClasses _ cs => cs.all fun a => cs.all (pair fs a)
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | _ => false

def check (xs ys : List Axiom) : Bool := ys.all (goal (xs.filterMap read))

/-- Reordering either set of axioms or repeating facts and goals
does not affect the comparison. -/
theorem check_congr {xs xs' ys ys' : List Axiom}
    (left : ∀ a, a ∈ xs ↔ a ∈ xs') (right : ∀ a, a ∈ ys ↔ a ∈ ys') :
    check xs ys = check xs' ys' := by
  have facts (f : Fact) : f ∈ xs.filterMap read ↔ f ∈ xs'.filterMap read := by
    simp only [List.mem_filterMap, left]
  have req (a : WfIri) (r : WfIri × String) : r ∈ requirements (xs.filterMap read) a ↔
      r ∈ requirements (xs'.filterMap read) a := by
    simp only [requirements, List.mem_filterMap, left]
  have incl : below (xs.filterMap read) = below (xs'.filterMap read) := by
    funext a b
    rw [Bool.eq_iff_iff]
    simp only [below, Bool.or_eq_true, List.any_eq_true, facts]
  have bound : bounded (xs.filterMap read) = bounded (xs'.filterMap read) := by
    funext a b p
    rw [Bool.eq_iff_iff]
    simp only [bounded, List.any_eq_true, facts, incl]
  have pairs : pair (xs.filterMap read) = pair (xs'.filterMap read) := by
    funext a b
    unfold pair
    split
    · rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, List.any_eq_true, req, bound]
    · rfl
  have goals : goal (xs.filterMap read) = goal (xs'.filterMap read) := by
    funext ax
    unfold goal
    split <;> first | rfl | simp only [pairs]
  rw [Bool.eq_iff_iff]
  simp only [check, List.all_eq_true, goals, right]

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {fs : List Fact} {xs : List Axiom}
    {a b p : WfIri} {x : Obj}

private def valid (I : DS.Interpretation v Obj Data) : Fact → Prop
  | .value c q s => Text s ∧ ∀ y, I.expr (.cls c) y → I.dp q y (I.literal (plain s))
  | .sub c d => ∀ y, I.expr (.cls c) y → I.expr (.cls d) y
  | .bound c q => ∀ y, I.expr (.cls c) y → I.expr (.dataMaxCard 1 q none) y
  | .functional q => ∀ y, I.expr (.dataMaxCard 1 q none) y

private theorem read_sound (laws : Laws D) (sat : I.Satisfies fun a => a ∈ xs) :
    ∀ f ∈ xs.filterMap read, valid I f := by
  intro f hf
  obtain ⟨ax,mem,eq⟩ := List.mem_filterMap.mp hf
  unfold read at eq
  split at eq
  · rename_i ann c q l
    dsimp only at eq
    split at eq <;> try contradiction
    rename_i ok
    cases eq
    refine ⟨ok.1,?_⟩
    intro y hy
    have edge := sat _ mem y hy
    rw [DS.Interpretation.expr] at edge
    have same : I.literal l = I.literal (plain (textOf l)) := by
      rcases ok.2 with e | e
      · exact congrArg I.literal e
      · exact (congrArg I.literal e).trans ((laws.literal_string_plain_iff I ok.1 ok.1).mpr rfl)
    rwa [same] at edge
  · cases eq
    exact sat _ mem
  · cases eq
    exact sat _ mem
  · cases eq
    intro y hy
    have count := sat _ mem y hy
    simp only [DS.Interpretation.expr] at count ⊢
    exact count.2
  · cases eq
    exact (I.functionalDataProperty_iff_maxOne ..).mp (sat _ mem)
  · contradiction

variable (ok : ∀ f ∈ fs, valid I f)
include ok

private theorem requirements_sound {s : String} (mem : (p,s) ∈ requirements fs a) :
    Text s ∧ ∀ y, I.expr (.cls a) y → I.dp p y (I.literal (plain s)) := by
  obtain ⟨f,hf,hit⟩ := List.mem_filterMap.mp mem
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases hit
  subst_vars
  exact ok _ hf

private theorem below_sound (h : below fs a b = true) (ha : I.expr (.cls a) x) :
    I.expr (.cls b) x := by
  simp only [below, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with rfl | ⟨f,hf,hit⟩
  · exact ha
  · split at hit <;> try contradiction
    simp only [Bool.and_eq_true, beq_iff_eq] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ok _ hf x ha

private theorem bounded_sound (h : bounded fs a b p = true)
    (ha : I.expr (.cls a) x) (hb : I.expr (.cls b) x) :
    I.expr (.dataMaxCard 1 p none) x := by
  obtain ⟨f,hf,hit⟩ := List.any_eq_true.mp h
  split at hit
  · rw [eq_of_beq hit]
    exact ok _ hf x
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hit
    obtain ⟨rfl,left | right⟩ := hit
    · exact ok _ hf x (below_sound ok left ha)
    · exact ok _ hf x (below_sound ok right hb)
  · contradiction

private theorem pair_sound (laws : Laws D) {c d : ClassExpr}
    (h : pair fs c d = true) (distinct : Structural.classId c ≠ Structural.classId d) :
    ∀ y, ¬ (I.expr c y ∧ I.expr d y) := by
  unfold pair at h
  split at h
  · rcases Bool.or_eq_true_iff.mp h with eq | proof
    · exact False.elim (distinct (congrArg (fun a => Structural.classId (.cls a)) (eq_of_beq eq)))
    obtain ⟨⟨p,s⟩,hs,rest⟩ := List.any_eq_true.mp proof
    obtain ⟨⟨q,t⟩,ht,hit⟩ := List.any_eq_true.mp rest
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hit
    obtain ⟨⟨rfl,ne⟩,bound⟩ := hit
    obtain ⟨textS,left⟩ := requirements_sound ok hs
    obtain ⟨textT,right⟩ := requirements_sound ok ht
    rintro y ⟨ha,hb⟩
    have one := (I.dataMaxOne_unqualified _ _).mp (bounded_sound ok bound ha hb)
    exact ne ((laws.literal_plain_iff I textS textT).mp (one _ _ (left y ha) (right y hb)))
  · contradiction

private theorem goal_sound (laws : Laws D) {ax : Axiom} (h : goal fs ax = true) :
    I.holds ax := by
  unfold goal at h
  split at h
  · simp only [List.all_eq_true] at h
    exact fun c hc d hd => pair_sound ok laws (h c hc d hd)
  all_goals first | exact True.intro | contradiction

omit ok in
theorem sound (v : DS.Vocabulary D) (laws : DS.Strings.Laws D) {xs ys : List Axiom}
    (h : check xs ys = true) : DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v ..).mpr
  intro U W J sat
  exact J.satisfies_model fun ax mem =>
    goal_sound (read_sound laws sat) laws (List.all_eq_true.mp h ax mem)

#print axioms check_congr
#print axioms sound
end L4Factoidal.OWL.StringDisjointCheck
