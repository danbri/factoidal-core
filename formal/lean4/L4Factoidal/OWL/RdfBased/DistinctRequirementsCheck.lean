/-
A refutation client for OWL 2 RDF-Based Semantics (2012), Tables 5.5,
5.6, 5.8 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

At one source, prove enough existential restrictions and an upper
bound. At an arbitrary target, prove the selected fillers pairwise
disjoint. The targets need not occur in the input graph and a name
difference alone never establishes that two targets are distinct.
-/
import L4Factoidal.OWL.RdfBased.CardinalityInput
import L4Factoidal.OWL.RdfBased.CardinalityConflict
import L4Factoidal.OWL.RdfBased.PointCheck

namespace L4Factoidal.OWL.RdfBased.DistinctRequirementsCheck
open L4Factoidal.RDF Spec2004 RL RestrictionTables RestrictionIndex ClauseCheck CardinalityInput

private abbrev Clauses := List (Clause (Term × Bool))

private def forced (cs : Clauses) (root c : Term) : Bool :=
  refute 0 ([((root,false),true)] :: [((c,true),false)] :: cs)

private def apart (cs : Clauses) (r s : Step) : Bool :=
  refute 0 ([((r.filler,true),true)] :: [((s.filler,true),true)] :: cs)

/-- Overlapping demands may coexist with a sufficient disjoint
family. Keep a greedy subset, skipping redundant requirements. -/
private def select (cs : Clauses) : List Step → List Step
  | [] => []
  | s :: rest =>
    let kept := select cs rest
    if kept.all (apart cs s) then s :: kept else kept

private theorem select_spec (cs : Clauses) (rs : List Step) :
    select cs rs ⊆ rs ∧ (select cs rs).Pairwise fun r s => apart cs r s = true := by
  induction rs with
  | nil => exact ⟨List.Subset.refl _,.nil⟩
  | cons r rs ih =>
    simp only [select]
    split
    · rename_i ok
      exact ⟨List.cons_subset_cons _ ih.1,.cons (List.all_eq_true.mp ok) ih.2⟩
    · exact ⟨fun _ h => .tail _ (ih.1 h),ih.2⟩

private def upper : Bound → Bool
  | .maximum | .exactly => true
  | .minimum => false

private def conflict (xs : List Triple) (cs : Clauses) (rs : List Step) (e : Entry) : Bool :=
  upper e.kind &&
    let options := rs.filter fun s => s.positive && sub xs s.role e.property.toTerm
    e.n < options.length && (PointCheck.roots xs).any fun root =>
      forced cs root e.node.toTerm &&
      let active := options.filter fun s => forced cs root s.name
      e.n < active.length && e.n < (select cs active).length

/-- Cheap guards precede clause generation. Limit work by the size
of the resource graph and number of steps, never by expanding a
cardinality literal to a list of that size. -/
def clash (xs : List Triple) : Bool :=
  xs.any (fun t => t.p == owlSomeValuesFrom) &&
  xs.any (fun t => t.p == owlMaxCardinality || t.p == owlCardinality) &&
  AliasProjection.compatible xs &&
    let rows := Legacy.ordered (resources xs)
    rows.length ≤ 384 &&
      let rs := steps rows
      rs.length ≤ 24 && (PointCheck.roots rows).length ≤ 16 &&
        (entries xs).any (conflict rows (PointClauses.clauses rows) rs)

variable {xs ys : List Triple}

theorem clash_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : clash xs = clash ys := by
  have res : SharedRestrictionCheck.resourceOnly (resources xs) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨s,q,o⟩ hit
    have ok := (List.mem_filter.mp hit).2
    change o.toSubject?.isSome = true at ok
    cases o <;> first | rfl | contradiction
  apply Bool.eq_iff_iff.mpr
  simp only [clash,Bool.and_eq_true,List.any_eq_true,same,entries_congr same,
    AliasProjection.compatible_congr same,Legacy.ordered_congr (resources_congr same) res]

variable {i : RDF.Interp} {p : Parameters i} {a : BnodeAssignment i.idom}
    (h : SemanticTables i p) (holds : GraphDen.HoldsAll i a (.ofList xs))
include h holds

private theorem forced_sound {root c : Term}
    (ok : forced (PointClauses.clauses xs) root c = true) :
    icext i (denotTerm i a root) (denotTerm i a c) := by
  apply Classical.byContradiction
  intro absent
  refine refute_sound ok (NominalClauses.value i a (denotTerm i a root)) ?_
  intro d hd
  rcases List.mem_cons.mp hd with rfl | rest
  · exact ⟨_,List.mem_cons_self,iff_of_true rfl rfl⟩
  rcases List.mem_cons.mp rest with rfl | mem
  · exact ⟨_,List.mem_cons_self,iff_of_false absent Bool.false_ne_true⟩
  exact PointClauses.sound h holds _ _ mem

private theorem apart_sound {r s : Step}
    (ok : apart (PointClauses.clauses xs) r s = true) (y : i.idom)
    (left : icext i y (denotTerm i a r.filler)) (right : icext i y (denotTerm i a s.filler)) :
    False := by
  refine refute_sound ok (NominalClauses.value i a y) ?_
  intro d hd
  rcases List.mem_cons.mp hd with rfl | rest
  · exact ⟨_,List.mem_cons_self,iff_of_true left rfl⟩
  rcases List.mem_cons.mp rest with rfl | mem
  · exact ⟨_,List.mem_cons_self,iff_of_true right rfl⟩
  exact PointClauses.sound h holds _ _ mem

private theorem conflict_sound {e : Entry}
    (onP : i.iext (i.iIri owlOnProperty) (denotSubject i a e.node) (denotSubject i a e.property))
    (count : i.iext (i.iIri e.kind.predicate) (denotSubject i a e.node) (p.numbers.value e.n))
    (ok : conflict xs (PointClauses.clauses xs) (steps xs) e = true) : False := by
  simp only [conflict,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨kind,_,root,_,atRoot,_,size⟩ := ok
  have den (s : Subject) : denotTerm i a s.toTerm = denotSubject i a s := by
    cases s <;> rfl
  have mem := forced_sound h holds atRoot
  rw [den] at mem
  have limit := (h.restrictions.cardinality e.kind _ e.n _ count onP _).mp mem
  let active := ((steps xs).filter fun s =>
    s.positive && sub xs s.role e.property.toTerm).filter fun s =>
      forced (PointClauses.clauses xs) root s.name
  let kept := select (PointClauses.clauses xs) active
  obtain ⟨subset,pairs⟩ := select_spec (PointClauses.clauses xs) active
  let fillers := kept.map fun s => denotTerm i a s.filler
  have many : Direct.AtLeast fillers.length
      (i.iext (denotSubject i a e.property) (denotTerm i a root)) := by
    apply CardinalityConflict.disjoint_targets h (cs := fillers)
    · intro c hc
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
      obtain ⟨hit,yes⟩ := List.mem_filter.mp (subset hs)
      obtain ⟨step,positive⟩ := List.mem_filter.mp hit
      obtain ⟨pos,role⟩ := Bool.and_eq_true_iff.mp positive
      obtain ⟨onS,fill⟩ := steps_sound holds step
      rw [if_pos pos] at fill
      have link := sub_sound holds role
      rw [den] at link
      exact ⟨_,_,forced_sound h holds yes,onS,fill,link⟩
    · apply List.pairwise_map.mpr
      exact pairs.imp fun test => apart_sound h holds test
  have gt : e.n < fillers.length := by rw [List.length_map]; exact size
  have ub : e.kind = .maximum ∨ e.kind = .exactly := by
    cases he : e.kind <;> rw [he] at kind <;> first | contradiction | simp
  exact CardinalityConflict.incompatible (b := .minimum) (.inl rfl) ub
    (fun _ hit => hit) gt many limit

omit h holds in
theorem clash_sound (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) (ok : clash xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  simp only [clash,Bool.and_eq_true,List.any_eq_true] at ok
  obtain ⟨⟨_,compat⟩,_,_,e,mem,hit⟩ := ok
  refine ⟨AliasProjection.exists_compatible compat,?_⟩
  intro g pg proj consistent
  obtain ⟨v,i,l,p,embed,sem,cover,a,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  obtain ⟨onP,count⟩ := CardinalityInput.read proj sat sem cover mem
  have rows : GraphDen.HoldsAll i a (.ofList (Legacy.ordered (resources xs))) := by
    intro t ht
    exact resources_hold proj sat _ ((Legacy.mem_ordered t _).mp ht)
  exact conflict_sound sem.tables rows onP count hit

#print axioms clash_congr
#print axioms clash_sound
end L4Factoidal.OWL.RdfBased.DistinctRequirementsCheck
