/-
A bounded client of FiniteGrowth. Each arc carries a proved inequality
between the sizes of two class extensions. No source or target is
inferred from a property name or from a catalogue identifier.
-/
import L4Factoidal.OWL.RdfBased.FiniteGrowth
import L4Factoidal.OWL.RdfBased.CardinalityInput
import L4Factoidal.OWL.RdfBased.RestrictionIndex

namespace L4Factoidal.OWL.RdfBased.FiniteGrowthCheck
open L4Factoidal.RDF RL RestrictionIndex BooleanCheck CardinalityInput

private def edge (xs : List Triple) (x : Term) (p : WfIri) (y : Term) : Bool :=
  xs.any fun t => t.s.toTerm == x && t.p == p && t.o == y

private def arcs (xs : List Triple) : List (Term × Term) :=
  (xs.flatMap fun t =>
    if t.p = owlEquivalentClass then [(t.s.toTerm,t.o),(t.o,t.s.toTerm)]
    else if t.p = rdfsSubClassOf then [(t.s.toTerm,t.o)]
    else []) ++
  ((steps xs).filter fun r =>
    r.positive && edge xs r.role rdfType (.iri owlInverseFunctionalProperty)).map
      fun r => (r.name,r.filler)

/-- Include the starting point and all endpoints reached by up to n arcs. -/
private def reach (edges : List (Term × Term)) (start : Term) : Nat → List Term
  | 0 => [start]
  | n+1 =>
    let seen := reach edges start n
    (seen ++ (edges.filter fun e => seen.contains e.1).map Prod.snd).eraseDups

private def run (xs : List Triple) : Bool :=
  let edges := arcs xs
  (expressions xs owlOneOf).any fun e =>
    !e.operands.isEmpty &&
    let bigger := reach edges e.name 6
    (expressions xs owlUnionOf).any fun group =>
      match group.operands with
      | [b,c] => bigger.contains b && bigger.contains c &&
          edge xs b owlDisjointWith c && (reach edges group.name 6).contains e.name
      | _ => false

def clash (xs : List Triple) : Bool :=
  xs.any (·.p == owlOneOf) && xs.any (·.p == owlUnionOf) &&
  AliasProjection.compatible xs && run (Legacy.ordered (resources xs))

variable {xs ys : List Triple} {i : RDF.Interp} {p : Parameters i}
    {a : BnodeAssignment i.idom}

theorem clash_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : clash xs = clash ys := by
  have res : SharedRestrictionCheck.resourceOnly (resources xs) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨s,q,o⟩ hit
    have ok := (List.mem_filter.mp hit).2
    change o.toSubject?.isSome = true at ok
    cases o <;> first | rfl | contradiction
  apply Bool.eq_iff_iff.mpr
  simp only [clash,Bool.and_eq_true,List.any_eq_true,same,
    AliasProjection.compatible_congr same,Legacy.ordered_congr (resources_congr same) res]

variable (h : SemanticTables i p) (holds : GraphDen.HoldsAll i a (.ofList xs))

include holds in
private theorem edge_sound {x y : Term} {q : WfIri} (hit : edge xs x q y = true) :
    i.iext (i.iIri q) (denotTerm i a x) (denotTerm i a y) := by
  simp only [edge,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨⟨s,b,c⟩,mem,⟨rfl,rfl⟩,rfl⟩ := hit
  cases s <;> exact holds _ mem

include h holds

private theorem arc_sound {x y : Term} (hit : (x,y) ∈ arcs xs) :
    FiniteGrowth.Le i (denotTerm i a x) (denotTerm i a y) := by
  rcases List.mem_append.mp hit with cls | role
  · obtain ⟨⟨s,q,t⟩,mem,part⟩ := List.mem_flatMap.mp cls
    have link : i.iext (i.iIri q) (denotTerm i a s.toTerm) (denotTerm i a t) := by
      cases s <;> exact holds _ mem
    split at part
    · rename_i eq
      change q = owlEquivalentClass at eq
      rw [eq] at link
      have iff := ((h.relations.equivalentClass _ _).mp link).2.2
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at part
      rcases part with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact FiniteGrowth.subset fun z => (iff z).mp
      · exact FiniteGrowth.subset fun z => (iff z).mpr
    split at part
    · rename_i eq
      change q = rdfsSubClassOf at eq
      rw [eq] at link
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp part)
      exact FiniteGrowth.subset ((h.relations.subClassOf _ _).mp link).2.2
    contradiction
  obtain ⟨r,mem,eq⟩ := List.mem_map.mp role
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨hit,act⟩ := List.mem_filter.mp mem
  obtain ⟨yes,inv⟩ := Bool.and_eq_true_iff.mp act
  obtain ⟨prop,fill⟩ := steps_sound holds hit
  rw [if_pos yes] at fill
  exact FiniteGrowth.someValues h prop fill (edge_sound holds inv)

private theorem reach_sound {x y : Term} {n : Nat} (hit : y ∈ reach (arcs xs) x n) :
    FiniteGrowth.Le i (denotTerm i a x) (denotTerm i a y) := by
  induction n generalizing y with
  | zero =>
    obtain rfl := List.mem_singleton.mp hit
    exact fun _ h => h
  | succ n ih =>
    rw [reach,List.mem_eraseDups,List.mem_append] at hit
    rcases hit with earlier | step
    · exact ih earlier
    obtain ⟨⟨b,c⟩,mem,rfl⟩ := List.mem_map.mp step
    obtain ⟨arc,prev⟩ := List.mem_filter.mp mem
    exact FiniteGrowth.trans (ih (List.contains_iff_mem.mp prev)) (arc_sound h holds arc)

private theorem run_false (hit : run xs = true) : False := by
  obtain ⟨e,he,found⟩ := List.any_eq_true.mp hit
  obtain ⟨nonempty,unions⟩ := Bool.and_eq_true_iff.mp found
  obtain ⟨g,hg,part⟩ := List.any_eq_true.mp unions
  obtain ⟨s,items,enum⟩ := expression_sound holds he
  obtain ⟨t,parts,union⟩ := expression_sound holds hg
  split at part
  · rename_i b c eq
    rw [eq,List.map_cons,List.map_cons,List.map_nil] at parts
    simp only [Bool.and_eq_true,List.contains_iff_mem] at part
    obtain ⟨⟨⟨ab,ac⟩,apart⟩,da⟩ := part
    apply FiniteGrowth.conflict h _ enum items union parts (edge_sound holds apart)
      (reach_sound h holds ab) (reach_sound h holds ac) (reach_sound h holds da)
    simpa using nonempty
  contradiction

omit h holds in
theorem clash_sound (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Spec2004.Reading) (multiple : Bool) (ok : clash xs = true) :
    (∃ (g : Spec2004.Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Spec2004.Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  simp only [clash,Bool.and_eq_true] at ok
  refine ⟨AliasProjection.exists_compatible ok.1.2,?_⟩
  intro g pg proj consistent
  obtain ⟨v,i,l,p,embed,sem,cover,a,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  have valid : GraphDen.HoldsAll i a (.ofList (Legacy.ordered (resources xs))) :=
    fun t ht => resources_hold proj sat t ((Legacy.mem_ordered t _).mp ht)
  exact run_false sem.tables valid ok.2

#print axioms clash_congr
#print axioms clash_sound
end L4Factoidal.OWL.RdfBased.FiniteGrowthCheck
