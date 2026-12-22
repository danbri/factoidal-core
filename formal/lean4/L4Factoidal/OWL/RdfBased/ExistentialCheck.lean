/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5, Table 5.6.
A one-sided search for chains of unnamed successors. The premise
and goal may use the same blank labels. Only the goal assignment is
extended. A failed search gives no evidence of non-entailment.
-/
import L4Factoidal.OWL.RdfBased.ExistentialWitness
import L4Factoidal.OWL.RdfBased.LegacyScope
import L4Factoidal.OWL.RdfBased.ResourceOrder

namespace L4Factoidal.OWL.RdfBased.ExistentialCheck
open L4Factoidal.RDF RL ExistentialWitness
open SharedRestrictionCheck (resourceOnly graph2004 compatible_resource project_resource)

variable {xs ys : List Triple} {ws : List Witness} {w : Witness}
  {i : RDF.Interp} {p : Parameters i} {α β : BnodeAssignment i.idom}

private def unused (ws : List Witness) (bs : List BNodeId) : Bool :=
  bs.all fun b => ws.all fun w => decide (w.label ≠ b)

private theorem unused_iff {bs : List BNodeId} :
    unused ws bs = true ↔ ∀ b ∈ bs, ∀ w ∈ ws, w.label ≠ b := by
  simp only [unused,List.all_eq_true,decide_eq_true_eq]

private def below (xs : List Triple) (c : Term) (r : Subject) : Bool :=
  decide (c = r.toTerm ∨ (⟨r,owlEquivalentClass,c⟩ : Triple) ∈ xs) ||
    xs.any fun t => decide (c = t.s.toTerm ∧ t.o = r.toTerm ∧
      (t.p = rdfsSubClassOf ∨ t.p = owlEquivalentClass))

private theorem below_sound {c : Term} {r : Subject} (ok : below xs c r = true) :
    Below (.ofList xs) c r := by
  simp only [below,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  rcases ok with (eq | rev) | ⟨⟨u,q,z⟩,hit,eq,rfl,rfl|rfl⟩
  · exact .inl eq
  · exact .inr (.inl rev)
  · exact .inr (.inr ⟨u,eq,.inl hit⟩)
  · exact .inr (.inr ⟨u,eq,.inr hit⟩)

/-- The subject is either an unchanged premise resource with a type
assertion or a previous witness known to meet its filler condition. -/
private def member (xs : List Triple) (ws : List Witness) (x r : Subject) : Bool :=
  (unused ws (subjectBnodes x) &&
    xs.any fun t => t.s == x && t.p == rdfType && below xs t.o r) ||
  (ws.any fun w => x == .bnode w.label && below xs w.filler r)

private theorem member_sound (holds : GraphDen.HoldsAll i α (.ofList xs))
    (prev : Realizes i α β (· ∈ ws)) {x r : Subject} (ok : member xs ws x r = true) :
    ∃ c, icext i (denotSubject i β x) (denotTerm i α c) ∧ Below (.ofList xs) c r := by
  simp only [member,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at ok
  rcases ok with ⟨same,⟨s,q,o⟩,hit,⟨rfl,rfl⟩,link⟩ | ⟨u,hit,rfl,link⟩
  · refine ⟨o,?_,below_sound link⟩
    rw [denot_subject_agree i (a2 := α) (fun b hb => prev.unchanged b (unused_iff.mp same b hb))]
    exact holds _ hit
  · exact ⟨u.filler,(prev.holds u hit).2,below_sound link⟩

private def candidate (xs : List Triple) (ws : List Witness) (t : Triple) : Option Witness :=
  match t.o with
  | .bnode b =>
    if decide (b ∉ subjectBnodes t.s) &&
        ws.all (fun u => decide (u.label ≠ b ∧ b ∉ subjectBnodes u.subject)) then
      xs.findSome? fun f =>
        if f.p == owlSomeValuesFrom &&
            decide ((⟨f.s,owlOnProperty,.iri t.p⟩ : Triple) ∈ xs) &&
            member xs ws t.s f.s then
          some ⟨t.s,t.p,b,f.o⟩
        else none
    else none
  | _ => none

private theorem candidate_sound (tables : SemanticTables i p)
    (holds : GraphDen.HoldsAll i α (.ofList xs)) (prev : Realizes i α β (· ∈ ws))
    {t : Triple} (ok : candidate xs ws t = some w) :
    ∃ γ, Realizes i α γ (· ∈ w :: ws) := by
  rw [candidate] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i fresh
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at fresh
  obtain ⟨pre,⟨r,q,o⟩,post,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp ok
  have hf : (⟨r,q,o⟩ : Triple) ∈ xs := by rw [eq]; simp
  split at hit <;> try contradiction
  rename_i applies
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at applies
  obtain ⟨⟨rfl,onProp⟩,typed⟩ := applies
  cases hit
  obtain ⟨c,mem,link⟩ := member_sound holds prev typed
  simp only [List.mem_cons]
  exact prev.extend fresh.1 fresh.2 (successor tables holds mem link onProp hf)

/-- Each successful step binds a previously unused goal label.
The number of goal edges bounds the number of steps, regardless
of recursion among class descriptions in the premise. -/
private def expand (xs ys : List Triple) : Nat → List Witness → List Witness
  | 0,ws => ws
  | n+1,ws =>
    match ys.findSome? (candidate xs ws) with
    | none => ws
    | some w => expand xs ys n (w :: ws)

private theorem expand_sound (tables : SemanticTables i p)
    (holds : GraphDen.HoldsAll i α (.ofList xs)) (ys : List Triple) (n : Nat)
    (prev : Realizes i α β (· ∈ ws)) :
    ∃ γ, Realizes i α γ (· ∈ expand xs ys n ws) := by
  induction n generalizing ws β with
  | zero => exact ⟨β,prev⟩
  | succ n ih =>
    rw [expand]
    split
    · exact ⟨β,prev⟩
    · rename_i hit
      obtain ⟨_,_,_,_,ok,_⟩ := List.findSome?_eq_some_iff.mp hit
      obtain ⟨_,more⟩ := candidate_sound tables holds prev ok
      exact ih more

private def reached (xs : List Triple) (ws : List Witness) (t : Triple) : Bool :=
  (decide (t ∈ xs) && unused ws (tripleBnodes t)) ||
  decide (t.p = rdfType ∧ t.o = .iri owlThing) ||
  ws.any fun w =>
    decide (t = ⟨w.subject,w.property,.bnode w.label⟩) ||
    (decide (t = ⟨.bnode w.label,rdfType,w.filler⟩) && unused ws (termBnodes w.filler))

private theorem reached_sound (tables : SemanticTables i p)
    (holds : GraphDen.HoldsAll i α (.ofList xs)) (prev : Realizes i α β (· ∈ ws))
    {t : Triple} (ok : reached xs ws t = true) : TripleHolds i β t := by
  simp only [reached,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  rcases ok with (⟨hit,same⟩ | ⟨pr,obj⟩) | ⟨u,hit,rfl|⟨rfl,same⟩⟩
  · exact prev.copy (unused_iff.mp same) (holds _ hit)
  · rw [TripleHolds,pr,obj]
    exact tables.vocabulary.classes.thing.2 _
  · exact (prev.holds _ hit).1
  · change icext i (β u.label) (denotTerm i β u.filler)
    rw [denot_term_agree i (a2 := α) (fun b hb => prev.unchanged b (unused_iff.mp same b hb))]
    exact (prev.holds _ hit).2

/-- A proof with at least one new witness, checked against every
goal triple. Sorting determines a search order for competing choices.
The graph itself and the acceptance result ignore presentation order. -/
def check (xs ys : List Triple) : Bool :=
  resourceOnly xs && resourceOnly ys && ys.all (Legacy.inScope xs) &&
    let goals := Legacy.ordered ys
    let ws := expand (Legacy.ordered xs) goals goals.length []
    !ws.isEmpty && ys.all (reached xs ws)

theorem check_congr {xs' ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (target : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check xs ys = check xs' ys' := by
  have reach : reached xs = reached xs' := by
    funext ws t
    simp only [reached,source]
  unfold check
  rw [← Legacy.resource_congr source,← Legacy.resource_congr target,Legacy.scope_congr source,reach]
  by_cases hx : resourceOnly xs = true
  · by_cases hy : resourceOnly ys = true
    · rw [Legacy.ordered_congr source hx,Legacy.ordered_congr target hy]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,List.all_eq_true,target]
    · simp [hy]
  · simp [hx]

theorem proves (tables : SemanticTables i p) (holds : GraphDen.HoldsAll i α (.ofList xs))
    (ok : check xs ys = true) : GraphDen.Satisfies i (.ofList ys) := by
  have ordered : GraphDen.HoldsAll i α (.ofList (Legacy.ordered xs)) :=
    fun t ht => holds t ((Legacy.mem_ordered _ _).mp ht)
  obtain ⟨β,real⟩ := expand_sound tables ordered (Legacy.ordered ys) (Legacy.ordered ys).length
    (ws := []) (by simpa only [List.not_mem_nil] using Realizes.empty i α)
  have done := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  exact ⟨β,fun t ht => reached_sound tables holds real (List.all_eq_true.mp done t ht)⟩

theorem entails {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    (ok : check xs ys = true)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  rintro v i l p e sem sat _ rfl
  have rdf := sem.rdf.toRdfs
  obtain ⟨cover,model⟩ := (rdf.toRdf.satisfies_project (compatible_resource hx l)).mp (sat _ rfl)
  apply (rdf.toRdf.satisfies_project (compatible_resource hy l)).mpr
  have scope := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  refine ⟨Legacy.covered cover rdf sem.names scope,?_⟩
  rw [project_resource] at model ⊢
  obtain ⟨α,holds⟩ := model
  exact proves sem.tables holds ok

#print axioms candidate_sound
#print axioms expand_sound
#print axioms check_congr
#print axioms proves
#print axioms entails
end L4Factoidal.OWL.RdfBased.ExistentialCheck
