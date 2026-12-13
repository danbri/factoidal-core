/-
SPARQL 1.1 §18.3.1. Connect the two independent assignments of the
original BGP to a binding returned by the evaluator after name rewriting.
A result here concerns existence of a row with the specified values.
BgpAnswers connects multiplicities to the same witness relation.
-/
import L4Factoidal.SPARQL.BgpSpec
import L4Factoidal.Unified.SparqlAdequacy

namespace L4Factoidal.SPARQL.BgpSpec
open L4Factoidal.RDF
open L4Factoidal.Unified

/-- The two syntaxes agree before rewriting. The name premise is weaker
than VARNAME. It allows any name outside the reserved namespace. -/
inductive ReadsS : PatternSubject → Slot → Prop
  | var (v) (ok : isSyntheticBnodeVar v = false) : ReadsS (.var v) (.var v)
  | blank (b) : ReadsS (.bnode b) (.blank b)
  | iri (i) : ReadsS (.iri i) (.iri i)

inductive ReadsP : PatternTerm → (WfIri ⊕ String) → Prop
  | var (v) (ok : isSyntheticBnodeVar v = false) : ReadsP (.var v) (.inr v)
  | iri (i) : ReadsP (.iri i) (.inl i)

inductive ReadsO : PatternTerm → Slot → Prop
  | var (v) (ok : isSyntheticBnodeVar v = false) : ReadsO (.var v) (.var v)
  | blank (b) : ReadsO (.bnode b) (.blank b)
  | iri (i) : ReadsO (.iri i) (.iri i)
  | literal (l) : ReadsO (.literal l) (.literal l)

def Reads (tp : TriplePattern) (p : Pattern) : Prop :=
  ReadsS tp.s p.s ∧ ReadsP tp.p p.p ∧ ReadsO tp.o p.o

/-- §18.1.6. Repetition and order of triple patterns are immaterial. -/
def SamePattern (b : Bgp) (ps : PatternSet) : Prop :=
  (∀ tp ∈ b, ∃ p ∈ ps, Reads tp p) ∧ (∀ p ∈ ps, ∃ tp ∈ b, Reads tp p)

/-- Read the variable and existential parts of a mapping separately. -/
noncomputable def value (mu : AlgebraSpec.SMap) (σ : Assignment) (v : String) : Option Term :=
  if h : isSyntheticBnodeVar v = true then σ ((isSyntheticBnodeVar_iff v).mp h).choose
  else AlgebraSpec.sval v mu

/-- Lookup.
Says: a generated key reads the assignment to its original label.
Does not say: the label is assigned a value. -/
theorem blank_value (mu : AlgebraSpec.SMap) (σ : Assignment) (b : BNodeId) :
    value mu σ (syntheticBnodeVar b) = σ b := by
  have h := (isSyntheticBnodeVar_iff (syntheticBnodeVar b)).mpr ⟨b,rfl⟩
  rw [value, dif_pos h]
  exact congrArg σ (syntheticBnodeVar_injective.mp
    ((isSyntheticBnodeVar_iff _).mp h).choose_spec.symm)

private theorem instS {s a} (read : ReadsS s a) (mu : AlgebraSpec.SMap) (σ : Assignment)
    (m : Binding) (agree : ∀ v ∈ patternSubjectVars (rewriteBnodeSubject s),
      m.lookup v = value mu σ v) (x : Subject) :
    instSubject id m (rewriteBnodeSubject s) = some x ↔
      denote mu σ a = some x.toTerm := by
  cases read with
  | iri i => cases x <;> simp [rewriteBnodeSubject, instSubject, denote, Subject.toTerm]
  | var v ok =>
    have h := agree v (by simp [rewriteBnodeSubject, patternSubjectVars])
    simp only [value, ok, Bool.false_eq_true, ↓reduceDIte] at h
    simp only [rewriteBnodeSubject, instSubject, h, denote]
    cases x <;> split <;> simp_all [Subject.toTerm]
  | blank b =>
    have h := agree (syntheticBnodeVar b) (by simp [rewriteBnodeSubject, patternSubjectVars])
    rw [blank_value] at h
    simp only [rewriteBnodeSubject, instSubject, h, denote]
    cases x <;> split <;> simp_all [Subject.toTerm]

private theorem instO {o a} (read : ReadsO o a) (mu : AlgebraSpec.SMap) (σ : Assignment)
    (m : Binding) (agree : ∀ v ∈ patternTermVars (rewriteBnodeTerm o),
      m.lookup v = value mu σ v) :
    instObject id m (rewriteBnodeTerm o) = denote mu σ a := by
  cases read with
  | iri | literal => rfl
  | var v ok =>
    have h := agree v (by simp [rewriteBnodeTerm, patternTermVars])
    simpa [value, ok, instObject, rewriteBnodeTerm, denote] using h
  | blank b =>
    have h := agree (syntheticBnodeVar b) (by simp [rewriteBnodeTerm, patternTermVars])
    rw [blank_value] at h
    exact h

private theorem instP {p a} (read : ReadsP p a) (mu : AlgebraSpec.SMap) (σ : Assignment)
    (m : Binding) (agree : ∀ v ∈ patternTermVars (rewriteBnodeTerm p),
      m.lookup v = value mu σ v) (i : WfIri) :
    constructPredicate (rewriteBnodeTerm p) m = some i ↔
      (match (generalizing := false) a with
       | .inl k => k = i
       | .inr v => AlgebraSpec.sval v mu = some (.iri i)) := by
  cases read with
  | iri => simp [rewriteBnodeTerm, constructPredicate]
  | var v ok =>
    have h := agree v (by simp [rewriteBnodeTerm, patternTermVars])
    simp only [value, ok, Bool.false_eq_true, ↓reduceDIte] at h
    simp only [rewriteBnodeTerm, constructPredicate, h]
    split <;> simp_all

private theorem instantiated (m : Binding) (tp : TriplePattern) (t : Triple) :
    instTriple id m tp = some t ↔
    instSubject id m tp.s = some t.s ∧ constructPredicate tp.p m = some t.p ∧
      instObject id m tp.o = some t.o := by
  cases t
  unfold instTriple
  cases instSubject id m tp.s <;> simp
  cases constructPredicate tp.p m <;> simp
  cases instObject id m tp.o <;> simp

private theorem triple {tp p} (read : Reads tp p) (mu : AlgebraSpec.SMap) (σ : Assignment)
    (m : Binding) (agree : ∀ v ∈ tpVars (rewriteBnodeTriple tp), m.lookup v = value mu σ v)
    (t : Triple) :
    instTriple id m (rewriteBnodeTriple tp) = some t ↔ Instance mu σ p t := by
  simp only [tpVars, rewriteBnodeTriple, List.mem_append] at agree
  rw [instantiated]
  exact and_congr (instS read.1 mu σ m (fun v h => agree v (.inl (.inl h))) _)
    (and_congr (instP read.2.1 mu σ m (fun v h => agree v (.inl (.inr h))) _)
      (by rw [show (rewriteBnodeTriple tp).o = rewriteBnodeTerm tp.o from rfl,
        instO read.2.2 mu σ m (fun v h => agree v (.inr h))]))

private theorem matches_iff {b ps} (same : SamePattern b ps) (g : Graph)
    (mu : AlgebraSpec.SMap) (σ : Assignment) (m : Binding)
    (agree : ∀ v ∈ bgpVars (b.map rewriteBnodeTriple), m.lookup v = value mu σ v) :
    BgpMatches m (b.map rewriteBnodeTriple) g ↔
      ∀ p ∈ ps, ∃ t ∈ g, Instance mu σ p t := by
  have onTp (tp) (ht : tp ∈ b) (v) (hv : v ∈ tpVars (rewriteBnodeTriple tp)) :=
    agree v (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem ht, hv⟩)
  constructor
  · intro hm p hp
    obtain ⟨tp, ht, read⟩ := same.2 p hp
    obtain ⟨t, inst, mem⟩ := hm _ (List.mem_map_of_mem ht)
    exact ⟨t, (Graph.mem_iff _ _).mp mem, (triple read mu σ m (onTp tp ht) t).mp inst⟩
  · intro hw u hu
    obtain ⟨tp, ht, rfl⟩ := List.mem_map.mp hu
    obtain ⟨p, hp, read⟩ := same.1 tp ht
    obtain ⟨t, mem, inst⟩ := hw p hp
    exact ⟨t, (triple read mu σ m (onTp tp ht) t).mpr inst, (Graph.mem_iff _ _).mpr mem⟩

private theorem finite_binding (f : String → Option Term) (vs : List String) :
    ∃ m : Binding, ∀ v ∈ vs, m.lookup v = f v := by
  suffices h : ∃ m : Binding, ∀ v, m.lookup v = if v ∈ vs then f v else none by
    obtain ⟨m, hm⟩ := h
    exact ⟨m, fun v hv => (hm v).trans (if_pos hv)⟩
  induction vs with
  | nil => exact ⟨[], by simp [Binding.lookup]⟩
  | cons k ks ih =>
    obtain ⟨m, hm⟩ := ih
    cases h : f k with
    | none =>
      refine ⟨m, fun v => ?_⟩
      by_cases e : v = k <;> simp [hm, e, h]
    | some t =>
      refine ⟨(k,t) :: m, fun v => ?_⟩
      by_cases e : v = k
      · simp [Binding.lookup, e, h]
      · simp [Binding.lookup, e, Ne.symm e, hm]

/-- Syntax invariant.
Says: the rewritten pattern admits no triple-term patterns.
Does not say: the data graph is constrained to RDF 1.1 terms. -/
theorem ttFree {b ps} (same : SamePattern b ps) :
    BgpTtFree (b.map rewriteBnodeTriple) := by
  apply bgpTtFree_rewriteBnodes
  rintro ⟨s,p,o⟩ ht
  obtain ⟨⟨a,c,d⟩, _, hs, hp, ho⟩ := same.1 _ ht
  change ReadsS s a at hs
  change ReadsP p c at hp
  change ReadsO o d at ho
  exact ⟨by cases hs <;> trivial, by cases hp <;> trivial, by cases ho <;> trivial⟩

/-- For each pair of assignments with exactly the original domains, an
instance witness exists precisely when the evaluator returns a binding
with those values on the variables and the tagged blank nodes. The
comparison is pointwise and ignores association-list ordering. -/
theorem witness_iff_returned {b ps} (same : SamePattern b ps) (g : Graph)
    (mu : AlgebraSpec.SMap) (σ : Assignment) :
    Witness ps (GraphDen.ofList g) mu σ ↔
      (∀ v, (AlgebraSpec.sval v mu).isSome = true ↔ ∃ p ∈ ps, p.usesVar v) ∧
      (∀ k, (σ k).isSome = true ↔ ∃ p ∈ ps, p.usesBlank k) ∧
      ∃ m ∈ evalBgp (b.map rewriteBnodeTriple) g,
        ∀ v ∈ bgpVars (b.map rewriteBnodeTriple), m.lookup v = value mu σ v := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro good
    obtain ⟨m, hm⟩ := finite_binding (value mu σ) (bgpVars (b.map rewriteBnodeTriple))
    obtain ⟨row, returned, compat⟩ :=
      bgp_eval_complete (ttFree same) ((matches_iff same g mu σ m hm).mpr good)
    refine ⟨row, returned, ?_⟩
    intro v hv
    obtain ⟨a,b,ha,hb,e⟩ := compat v hv
    rw [hb, (Term.eqb_iff_eq b a).mp e, ← ha, hm v hv]
  · rintro ⟨m, mem, agree⟩
    exact (matches_iff same g mu σ m agree).mp (bgp_eval_sound mem)

#print axioms witness_iff_returned

end L4Factoidal.SPARQL.BgpSpec
