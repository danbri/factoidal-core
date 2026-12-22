/-
Positive entailment test for named links in OWL 2 Direct Semantics
(2012), Tables 4–6 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Use the range and domain equivalences in DirectRange. A subclass
restriction can transmit membership along a known link. The link can
come from an inverse property assertion. Each step is optional. Failure
to derive the goal leaves entailment open.
-/
import L4Factoidal.OWL.DirectRange

namespace L4Factoidal.OWL.RangeCheck
open L4Factoidal.RDF Struct

private inductive Fact where
  | member (a i : WfIri)
  | edge (p i j : WfIri)
  | inverse (p q : WfIri)
  | forward (p a b : WfIri)
  | backward (p a b : WfIri)
  | inert
  deriving DecidableEq

private def read : Axiom → Option Fact
  | .classAssertion _ (.cls a) (.named i) => some (.member a i)
  | .objectPropertyAssertion _ (.prop p) (.named i) (.named j) => some (.edge p i j)
  | .objectPropertyAssertion _ (.inverse p) (.named i) (.named j) => some (.edge p j i)
  | .inverseObjectProperties _ (.prop p) (.prop q) => some (.inverse p q)
  | .subClassOf _ (.cls a) (.allValuesFrom (.prop p) (.cls b)) => some (.forward p a b)
  | .subClassOf _ (.someValuesFrom (.prop p) (.cls a)) (.cls b) => some (.backward p a b)
  | .objectPropertyRange _ (.prop p) (.cls b) => some (.forward p DS.thing b)
  | .objectPropertyDomain _ (.prop p) (.cls b) => some (.backward p DS.thing b)
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => some .inert
  | _ => none

-- Each ordered pair of equivalent classes contributes an inclusion.
-- In the conclusion, proving just one direction would be insufficient.
private def inclusions : Axiom → List Axiom
  | .equivalentClasses _ cs => cs.flatMap fun a => cs.map fun b => .subClassOf [] a b
  | _ => []

private def reverseEdge : Fact → Fact → Option Fact
  | .inverse p q, .edge r i j =>
    if p = r then some (.edge q j i)
    else if q = r then some (.edge p j i) else none
  | _, _ => none

private def known (fs : List Fact) (a i : WfIri) : Bool :=
  a == DS.thing || decide (Fact.member a i ∈ fs)

private def applyRule (fs : List Fact) : Fact → Fact → Option Fact
  | .forward p a b, .edge r i j =>
    if p = r ∧ known fs a i then some (.member b j) else none
  | .backward p a b, .edge r i j =>
    if p = r ∧ known fs a j then some (.member b i) else none
  | _, _ => none

private def inverseRule : Fact → Bool
  | .inverse .. => true
  | _ => false

private def restriction : Fact → Bool
  | .forward .. | .backward .. => true
  | _ => false

private def isEdge : Fact → Bool
  | .edge .. => true
  | _ => false

-- One pass over relevant rule and edge pairs. There is no need to
-- pair two declarations, or to compare two unrelated class assertions.
private def step (fs : List Fact) (select : Fact → Bool)
    (join : Fact → Fact → Option Fact) : List Fact :=
  let edges := fs.filter isEdge
  fs ++ (fs.filter select).flatMap fun r => edges.filterMap (join r)

private def follows (fs : List Fact) : Fact → Bool
  | .inert => true
  | .member a i => known fs a i
  | other => decide (other ∈ fs)

def check (xs ys : List Axiom) : Bool :=
  if ys.all (fun a => (read a).isSome) then
    let base := (xs ++ xs.flatMap inclusions).filterMap read
    let edges := step base inverseRule reverseEdge
    let facts := step edges restriction (applyRule edges)
    ys.all fun a => (read a).any (follows facts)
  else false

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    (I : DS.Interpretation v Obj Data)

private def valid : Fact → Prop
  | .member a i => I.cls a (I.named i)
  | .edge p i j => I.obj p (I.named i) (I.named j)
  | .inverse p q => ∀ x y, I.obj p x y ↔ I.obj q y x
  | .forward p a b => ∀ x y, I.obj p x y → I.cls a x → I.cls b y
  | .backward p a b => ∀ x y, I.obj p x y → I.cls a y → I.cls b x
  | .inert => True

private theorem read_iff {a : Axiom} {f : Fact} (h : read a = some f) :
    I.holds a ↔ valid I f := by
  unfold read at h
  split at h <;> cases h
  · simp only [DS.Interpretation.holds, DS.Interpretation.expr, DS.Interpretation.individual, valid]
  · rfl
  · rfl
  · rfl
  · simp only [I.sub_all_iff, DS.Interpretation.expr, DS.Interpretation.op, valid]
  · simp only [I.some_sub_iff, DS.Interpretation.expr, DS.Interpretation.op, valid]
  · rw [I.range_iff_all _ [], I.sub_all_iff]
    simp only [DS.Interpretation.expr, DS.Interpretation.op, valid]
  · rw [I.domain_iff_some _ [], I.some_sub_iff]
    simp only [DS.Interpretation.expr, DS.Interpretation.op, valid]
  all_goals rfl

private theorem base_sound {xs : List Axiom} (sat : I.Satisfies (fun a => a ∈ xs)) :
    ∀ f ∈ (xs ++ xs.flatMap inclusions).filterMap read, valid I f := by
  intro f hf
  obtain ⟨a,mem,eq⟩ := List.mem_filterMap.mp hf
  apply (read_iff I eq).mp
  rcases List.mem_append.mp mem with h | more
  · exact sat a h
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp more
  unfold inclusions at h
  split at h
  · obtain ⟨x,hx,more⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp more
    exact I.equivalent_sub (sat _ he) hx hy
  · contradiction

private theorem reverse_sound {r a f : Fact}
    (rule : valid I r) (source : valid I a) (h : reverseEdge r a = some f) :
    valid I f := by
  unfold reverseEdge at h
  split at h
  · split at h
    · rename_i eq
      subst_vars
      cases h
      exact (rule _ _).mp source
    · split at h
      · rename_i eq
        subst_vars
        cases h
        exact (rule _ _).mpr source
      · contradiction
  · contradiction

private theorem known_sound {fs : List Fact} (ok : ∀ f ∈ fs, valid I f)
    {a i : WfIri} (h : known fs a i = true) : I.cls a (I.named i) := by
  simp only [known, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with rfl | h
  · exact I.thing _
  · exact ok _ h

private theorem apply_sound {fs : List Fact} (ok : ∀ f ∈ fs, valid I f)
    {r a f : Fact} (rule : valid I r) (source : valid I a) (h : applyRule fs r a = some f) :
    valid I f := by
  unfold applyRule at h
  split at h <;> try contradiction
  all_goals
    split at h <;> try contradiction
    rename_i pair
    obtain ⟨rfl,hc⟩ := pair
    cases h
    exact rule _ _ source (known_sound I ok hc)

private theorem step_sound {fs : List Fact} (ok : ∀ f ∈ fs, valid I f)
    (select : Fact → Bool) {join : Fact → Fact → Option Fact}
    (sound : ∀ {r a f}, valid I r → valid I a → join r a = some f → valid I f) :
    ∀ f ∈ step fs select join, valid I f := by
  intro f mem
  rcases List.mem_append.mp mem with h | h
  · exact ok _ h
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha,hit⟩ := List.mem_filterMap.mp h
  exact sound (ok _ (List.mem_filter.mp hr).1) (ok _ (List.mem_filter.mp ha).1) hit

private theorem follows_sound {fs : List Fact} (ok : ∀ f ∈ fs, valid I f)
    {f : Fact} (h : follows fs f = true) : valid I f := by
  unfold follows at h
  split at h
  · trivial
  · exact known_sound I ok h
  · exact ok _ (of_decide_eq_true h)

/-- A successful check suffices for entailment on the supplied axiom
closures, for any choice of vocabulary and datatype map. -/
theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v _ _).mpr
  intro U W J sat
  unfold check at h
  split at h <;> try contradiction
  have edges := step_sound J (base_sound J sat) inverseRule (reverse_sound J)
  have facts := step_sound J edges restriction (apply_sound J edges)
  apply J.satisfies_model
  intro a ha
  have test := List.all_eq_true.mp h a ha
  cases eq : read a with
  | none => simp [eq] at test
  | some f =>
    apply (read_iff J eq).mpr
    exact follows_sound J facts (by simpa [eq] using test)

#print axioms sound

end L4Factoidal.OWL.RangeCheck
