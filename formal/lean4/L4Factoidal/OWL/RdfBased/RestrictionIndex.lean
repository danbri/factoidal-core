/-
Finite premise lookup for OWL 2 RDF-Based Semantics, Tables 5.6,
5.8 and 5.12–5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Pair all matching assertions in a presentation of the graph. A
restriction can mention multiple properties and multiple fillers.
Each proof uses the same interpretation and blank node assignment.
The semantic implications are independent of this lookup strategy.
-/
import L4Factoidal.OWL.RdfBased.ModalWitness
import L4Factoidal.OWL.RdfBased.BooleanCheck

namespace L4Factoidal.OWL.RdfBased.RestrictionIndex
open L4Factoidal.RDF RL

structure Step where
  name : Term
  role : Term
  filler : Term
  positive : Bool
  deriving DecidableEq

variable {xs ys : List Triple} {i : RDF.Interp} {p : Parameters i}
  {a : BnodeAssignment i.idom}

/-- A positive step uses someValuesFrom. A negative step uses
allValuesFrom, whose failure supplies a counterexample. -/
def steps (xs : List Triple) : List Step :=
  xs.flatMap fun t =>
    if t.p = owlOnProperty then
      [true,false].flatMap fun positive =>
        xs.filterMap fun u =>
          if u.s = t.s ∧ u.p = (if positive then owlSomeValuesFrom else owlAllValuesFrom)
          then some ⟨t.s.toTerm,t.o,u.o,positive⟩ else none
    else []

/-- Membership depends only on two triples in the graph, including
when several occurrences of either triple are presented. -/
theorem mem_steps {r : Step} : r ∈ steps xs ↔
    ∃ s : Subject, r.name = s.toTerm ∧ ⟨s,owlOnProperty,r.role⟩ ∈ xs ∧
      ⟨s,if r.positive then owlSomeValuesFrom else owlAllValuesFrom,r.filler⟩ ∈ xs := by
  constructor
  · intro mem
    obtain ⟨⟨s,b,q⟩,role,decl⟩ := List.mem_flatMap.mp mem
    split at decl
    · rename_i hp
      change b = owlOnProperty at hp
      subst b
      obtain ⟨positive,_,found⟩ := List.mem_flatMap.mp decl
      obtain ⟨⟨u,d,c⟩,hit,pair⟩ := List.mem_filterMap.mp found
      by_cases same : u = s ∧ d = (if positive then owlSomeValuesFrom else owlAllValuesFrom)
      · rw [if_pos same] at pair
        obtain ⟨subj,pred⟩ := same
        subst u d
        cases Option.some.inj pair
        exact ⟨s,rfl,role,hit⟩
      · rw [if_neg same] at pair
        contradiction
    · contradiction
  · rintro ⟨s,name,role,fill⟩
    refine List.mem_flatMap.mpr ⟨_,role,?_⟩
    rw [if_pos rfl]
    refine List.mem_flatMap.mpr ⟨r.positive,by cases r.positive <;> simp,?_⟩
    refine List.mem_filterMap.mpr ⟨_,fill,?_⟩
    rw [if_pos ⟨rfl,rfl⟩,Option.some.injEq]
    change Step.mk s.toTerm r.role r.filler r.positive = r
    rw [← name]

theorem steps_sound (holds : GraphDen.HoldsAll i a (.ofList xs))
    {r : Step} (mem : r ∈ steps xs) :
    i.iext (i.iIri owlOnProperty) (denotTerm i a r.name) (denotTerm i a r.role) ∧
    i.iext (i.iIri (if r.positive then owlSomeValuesFrom else owlAllValuesFrom))
      (denotTerm i a r.name) (denotTerm i a r.filler) := by
  obtain ⟨s,name,role,fill⟩ := mem_steps.mp mem
  rw [name]
  cases s <;> exact ⟨holds _ role,holds _ fill⟩

private def asserted (xs : List Triple) (u : Term) (q : WfIri) (v : Term) : Bool :=
  xs.any fun t => t.s.toTerm == u && t.p == q && t.o == v

private theorem asserted_sound (holds : GraphDen.HoldsAll i a (.ofList xs))
    {u v : Term} {q : WfIri} (ok : asserted xs u q v = true) :
    i.iext (i.iIri q) (denotTerm i a u) (denotTerm i a v) := by
  simp only [asserted,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨s,b,c⟩,hit,⟨rfl,rfl⟩,rfl⟩ := ok
  cases s <;> exact holds _ hit

/-- Syntactic equality permits reuse of an edge without a typing
premise. The other case uses an explicit subproperty assertion. -/
def sub (xs : List Triple) (u v : Term) : Bool :=
  u == v || asserted xs u rdfsSubPropertyOf v

theorem sub_sound (holds : GraphDen.HoldsAll i a (.ofList xs))
    {u v : Term} (ok : sub xs u v = true) :
    denotTerm i a u = denotTerm i a v ∨
      i.iext (i.iIri rdfsSubPropertyOf) (denotTerm i a u) (denotTerm i a v) := by
  rw [sub,Bool.or_eq_true,beq_iff_eq] at ok
  rcases ok with eq | edge
  · exact .inl (congrArg (denotTerm i a) eq)
  · exact .inr (asserted_sound holds edge)

def inverse (xs : List Triple) (u v : Term) : Bool :=
  asserted xs u owlInverseOf v || asserted xs v owlInverseOf u

theorem inverse_sound (h : SemanticTables i p) (holds : GraphDen.HoldsAll i a (.ofList xs))
    {u v : Term} (ok : inverse xs u v = true)
    {x y : i.idom} (edge : i.iext (denotTerm i a u) x y) :
    i.iext (denotTerm i a v) y x := by
  rw [inverse,Bool.or_eq_true] at ok
  rcases ok with forward | backward
  · exact (((h.properties.inverse _ _).mp (asserted_sound holds forward)).2.2 x y).mp edge
  · exact (((h.properties.inverse _ _).mp (asserted_sound holds backward)).2.2 y x).mpr edge

/-- Look for a single declared functional superproperty of both
property terms. Missing declarations give no evidence of inequality. -/
def shared (xs : List Triple) (u v : Term) : Bool :=
  xs.any fun t => t.p == rdfType && t.o == .iri owlFunctionalProperty &&
    sub xs u t.s.toTerm && sub xs v t.s.toTerm

theorem shared_sound (h : SemanticTables i p) (holds : GraphDen.HoldsAll i a (.ofList xs))
    {u v : Term} (ok : shared xs u v = true)
    {x y z : i.idom} (edge : i.iext (denotTerm i a u) x y)
    (other : i.iext (denotTerm i a v) x z) : y = z := by
  simp only [shared,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨s,q,f⟩,hit,⟨⟨rfl,rfl⟩,left⟩,right⟩ := ok
  have functional : icext i (denotTerm i a s.toTerm) (i.iIri owlFunctionalProperty) := by
    cases s <;> exact holds _ hit
  exact ModalWitness.common_target h functional (sub_sound holds left) (sub_sound holds right)
    edge other

#print axioms mem_steps
#print axioms steps_sound
#print axioms sub_sound
#print axioms inverse_sound
#print axioms shared_sound
end L4Factoidal.OWL.RdfBased.RestrictionIndex
