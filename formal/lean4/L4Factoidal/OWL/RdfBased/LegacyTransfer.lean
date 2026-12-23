/-
A client of OWL 2 RDF-Based Semantics, Definition 4.5. This checks
applications of rbConclusions to a resource-only graph. It does not
rely on the assumptions about literals made by the other legacy rules.
It keeps the mandatory vocabulary rows and works under either reading
of the optional conditions for owl:onProperties.
-/
import L4Factoidal.OWL.RdfBased.LegacyVocabulary
import L4Factoidal.OWL.RdfBased.LegacyConditions
import L4Factoidal.OWL.RdfBased.LegacyScope
import L4Factoidal.OWL.RdfBased.ResourceOrder
import L4Factoidal.OWL.RdfBased.Engine

namespace L4Factoidal.OWL.RdfBased.Legacy
open L4Factoidal.RDF SharedRestrictionCheck

variable {i : RDF.Interp} {p : Parameters i} {v : Spec2004.Vocabulary}
  {l : Spec2004.Assignment i} {xml : String → Option i.idom}
  {xs ys : List Triple}

/-- Recover the exact domain of the general legacy theorem. -/
theorem conditions (rdf : Spec2004.Rdfs v l xml) (h : SemanticTables i p)
    (enabled : p.tuples.isSome = true) (extra : Datatypes i) : RdfBasedConditions i :=
  of_tables h (vocabClasses_of_tables rdf h) (extSub_of_tables h)
    (vocabProps_of_tables h enabled) extra

/-- For arbitrary projectable presentations, transfer requires agreement
between the literal assignments and coverage of the conclusion. -/
theorem transfer (ent : RbEntails xs ys) (rdf : Spec2004.Rdfs v l xml)
    (tables : SemanticTables i p) (enabled : p.tuples.isSome = true)
    (extra : Datatypes i)
    {g k : Spec2004.Graph2004} {pg : g.Projectable} {pk : k.Projectable}
    (prem : g.project pg = .ofList xs) (goal : k.project pk = .ofList ys)
    (left : Spec2004.Compatible l g pg) (right : Spec2004.Compatible l k pk)
    (names : v.Covers k) (sat : Spec2004.Satisfies v l g) : Spec2004.Satisfies v l k := by
  have model := ((rdf.toRdf.satisfies_project left).mp sat).2
  rw [prem] at model
  apply (rdf.toRdf.satisfies_project right).mpr
  refine ⟨names,?_⟩
  rw [goal]
  exact ent i (conditions rdf tables enabled extra) model

/-- Keep premises as well as newly derived triples. Only resource
conclusions can become the premise of a subsequent rule application.
Exclude newly generated subproperty assertions, since emptySubProp
depends on datatype disjointness even when there are no literals.
Also exclude new assertions about owl:onProperties so the optional
typing of this name is never needed, even in an intermediate step. -/
def step (xs ys : List Triple) : List Triple :=
  (xs ++ (rbConclusions xs ys).filter (fun t =>
    resourceOnly [t] && decide (t.p ≠ RL.rdfsSubPropertyOf ∧ t.s ≠ .iri owlOnProperties))).eraseDups

def rounds (ys : List Triple) (xs : List Triple) : Nat → List Triple
  | 0 => xs
  | fuel + 1 => step (rounds ys xs fuel) ys

/-- This is a sufficient test. A rejected request gives no answer.
Order and multiplicity disappear before any rule is applied. -/
def check (fuel : Nat) (xs ys : List Triple) : Bool :=
  resourceOnly xs && resourceOnly ys && ys.all (inScope xs) &&
  let results := rounds (ordered ys) (ordered xs) fuel
  ys.all (fun t => decide (t ∈ results))

theorem check_congr (fuel : Nat) {xs' ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (target : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check fuel xs ys = check fuel xs' ys' := by
  unfold check
  rw [← resource_congr source,← resource_congr target]
  by_cases hx : resourceOnly xs = true
  · by_cases hy : resourceOnly ys = true
    · rw [ordered_congr source hx,ordered_congr target hy,scope_congr source]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,List.all_eq_true,target]
    · simp [hy]
  · simp [hx]

private theorem keep {a : BnodeAssignment i.idom} (hc : ResourceConditions i false)
    (hx : resourceOnly xs = true) (ha : HoldsAll i a xs) (ys : List Triple) :
    resourceOnly (step xs ys) = true ∧ HoldsAll i a (step xs ys) := by
  constructor
  · apply List.all_eq_true.mpr
    intro t ht
    rcases List.mem_append.mp (List.mem_eraseDups.mp ht) with mem | mem
    · exact List.all_eq_true.mp hx _ mem
    · exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).1 _ (List.mem_singleton.mpr rfl)
  · intro t ht
    rcases List.mem_append.mp (List.mem_eraseDups.mp ht) with mem | mem
    · exact ha _ mem
    · obtain ⟨derives,guarded⟩ := List.mem_filter.mp mem
      obtain ⟨ne,mandatory⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp guarded).2
      refine rbDerives_scoped hc ha ?_ (fun eq => (ne eq).elim)
        (fun eq => (mandatory eq).elim) (rbConclusions_derives derives)
      intro s p lit mem
      have hit : false = true := List.all_eq_true.mp hx _ mem
      exact (Bool.false_ne_true hit).elim

/-- All inferred triples hold under the original assignment. A client may
therefore match an entire conclusion in the resulting graph at once. -/
theorem preserve {a : BnodeAssignment i.idom} (hc : ResourceConditions i false)
    (hx : resourceOnly xs = true) (ha : HoldsAll i a xs) (ys : List Triple) (fuel : Nat) :
    resourceOnly (rounds ys xs fuel) = true ∧ HoldsAll i a (rounds ys xs fuel) := by
  induction fuel with
  | zero => exact ⟨hx,ha⟩
  | succ _ ih => exact keep hc ih.1 ih.2 ys

/-- Each conclusion uses the same blank-node assignment. Separate
entailment proofs for individual triples would not suffice. -/
theorem sound {fuel : Nat} (h : check fuel xs ys = true)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true)
    (rdf : Spec2004.Rdfs v l xml) (names : Names.required v.iri)
    (tables : SemanticTables i p)
    (sat : Spec2004.Satisfies v l (graph2004 xs hx)) :
    Spec2004.Satisfies v l (graph2004 ys hy) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,scope⟩,proof⟩ := h
  obtain ⟨cover,model⟩ := (rdf.toRdf.satisfies_project (compatible_resource hx l)).mp sat
  rw [project_resource] at model
  obtain ⟨a,ha⟩ := model
  have ho : resourceOnly (ordered xs) = true :=
    (resource_congr (fun t => mem_ordered t xs)).trans hx
  have hold : HoldsAll i a (ordered xs) := fun t ht => ha t ((mem_ordered _ _).mp ht)
  have hc := resources_of_tables tables (vocabClasses_of_tables rdf tables)
    (extSub_of_tables tables) (vocabProps_for tables false (by simp))
  have all := (preserve hc ho hold (ordered ys) fuel).2
  apply (rdf.toRdf.satisfies_project (compatible_resource hy l)).mpr
  refine ⟨covered cover rdf names scope,?_⟩
  rw [project_resource]
  exact ⟨a,fun t ht => all t (proof t ht)⟩

/-- The resource checker transfers for every choice of datatype
meanings and both tuple options, without the eight legacy datatype laws. -/
theorem entails {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) {fuel : Nat}
    (h : check fuel xs ys = true) (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  rintro v i l p e sem sat _ rfl
  exact sound h hx hy sem.rdf.toRdfs sem.names sem.tables (sat _ rfl)

#print axioms transfer
#print axioms check_congr
#print axioms preserve
#print axioms sound
#print axioms entails
end L4Factoidal.OWL.RdfBased.Legacy
