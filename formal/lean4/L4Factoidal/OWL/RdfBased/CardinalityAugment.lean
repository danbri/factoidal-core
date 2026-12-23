/-
Graph client of OWL 2 RDF-Based Semantics, Tables 5.5, 5.6 and 5.9.

The original graph may contain literal cardinalities. Keep the
resource assertions, add proved complement and disjointness links
on existing restrictions, and pass that graph to the resource
refutation procedure. No fresh class or list is postulated.
-/
import L4Factoidal.OWL.RdfBased.CardinalityInput
import L4Factoidal.OWL.RdfBased.CardinalityConflict
import L4Factoidal.OWL.RdfBased.PointCheck
import L4Factoidal.OWL.RdfBased.MaximumLaws

namespace L4Factoidal.OWL.RdfBased.CardinalityAugment
open L4Factoidal.RDF Spec2004 RL RestrictionTables CardinalityInput

private def lower : Bound → Bool
  | .minimum | .exactly => true
  | .maximum => false

private def upper : Bound → Bool
  | .maximum | .exactly => true
  | .minimum => false

private def dual : Bound → Bound → Nat → Nat → Bool
  | .minimum,.maximum,n,m => n == m+1
  | .minimum,.exactly,n,m => n == 1 && m == 0
  | _,_,_,_ => false

/-- Only an equality of properties allows a complement inference.
An inclusion in the correct direction suffices for disjointness. -/
def comparePair (xs : List Triple) (u v : Entry) : List Triple :=
  if lower u.kind && upper v.kind && v.n < u.n then
    if u.property == v.property && dual u.kind v.kind u.n v.n then
      [⟨u.node,owlComplementOf,v.node.toTerm⟩]
    else if u.property == v.property ||
        decide ((⟨u.property,rdfsSubPropertyOf,v.property.toTerm⟩ : Triple) ∈ xs) then
      [⟨u.node,owlDisjointWith,v.node.toTerm⟩]
    else []
  else []

/-- A maximum at a single point gives no global functionality.
Require the universal class to be a subclass of the restriction. -/
private def global (xs : List Triple) (e : Entry) : List Triple :=
  match e.kind with
  | .maximum =>
    if e.n = 1 ∧ (⟨.iri owlThing,rdfsSubClassOf,e.node.toTerm⟩ : Triple) ∈ xs then
      [⟨e.property,rdfType,.iri owlFunctionalProperty⟩]
    else []
  | _ => []

def links (xs : List Triple) : List Triple :=
  let es := entries xs
  es.flatMap (global xs) ++ es.flatMap fun u => es.flatMap (comparePair xs u)

/-- Gate the quadratic comparison and subsequent search by the size
of the resource graph, independent of presentation and of the size
of any cardinality value. -/
def withinBudget (xs : List Triple) : Bool :=
  xs.any (fun t => t.p == owlMaxCardinality || t.p == owlMinCardinality ||
    t.p == owlCardinality) && (Legacy.ordered (resources xs)).length ≤ 192

def clash (xs : List Triple) : Bool :=
  withinBudget xs && AliasProjection.compatible xs &&
    !((links xs).isEmpty) && PointCheck.check (resources xs ++ links xs)

variable {xs ys : List Triple}

theorem budget_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    withinBudget xs = withinBudget ys := by
  have res : SharedRestrictionCheck.resourceOnly (resources xs) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨s,q,o⟩ hit
    have ok := (List.mem_filter.mp hit).2
    change o.toSubject?.isSome = true at ok
    cases o <;> first | rfl | contradiction
  apply Bool.eq_iff_iff.mpr
  simp only [withinBudget,Bool.and_eq_true,List.any_eq_true,same,
    Legacy.ordered_congr (resources_congr same) res]

theorem links_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) (t : Triple) :
    t ∈ links xs ↔ t ∈ links ys := by
  have pair : comparePair xs = comparePair ys := by
    funext u v
    simp only [comparePair,same]
  have globals : global xs = global ys := by
    funext e
    simp only [global,same]
  simp only [links,List.mem_append,List.mem_flatMap,entries_congr same,pair,globals]

theorem clash_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : clash xs = clash ys := by
  have empty : (links xs).isEmpty = (links ys).isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff,List.eq_nil_iff_forall_not_mem,links_congr same]
  have same' : ∀ t, t ∈ resources xs ++ links xs ↔ t ∈ resources ys ++ links ys := by
    intro t
    simp only [List.mem_append,resources_congr same,links_congr same]
  rw [clash,clash,budget_congr same,AliasProjection.compatible_congr same,empty,PointCheck.check_congr same']

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {i : RDF.Interp} {r : Reading} {multiple : Bool} {p : Parameters i} {embed : JointDatatypes.Domain o → i.idom}
    {g : Graph2004} {pg : g.Projectable} {l : Assignment i}
    {a : BnodeAssignment i.idom} {v : Vocabulary}
    (sem : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
    (proj : g.project pg = .ofList xs) (cover : v.Covers g) (sat : ∀ t, g t → Holds l a t)

include sem proj cover sat in
theorem sound : GraphDen.HoldsAll i a (.ofList (resources xs ++ links xs)) := by
  intro t ht
  rw [GraphDen.mem_ofList,List.mem_append] at ht
  rcases ht with mem | extra
  · exact resources_hold proj sat _ mem
  simp only [links,List.mem_append,List.mem_flatMap] at extra
  rcases extra with ⟨⟨z,q,b,n⟩,mem,hit⟩ | extra
  · obtain ⟨onP,num⟩ := CardinalityInput.read proj sat sem cover mem
    cases b <;> simp only [global] at hit <;> try contradiction
    split at hit
    · rename_i cond
      obtain ⟨rfl,top⟩ := cond
      obtain rfl := List.mem_singleton.mp hit
      have sub := ((sem.tables.relations.subClassOf _ _).mp
        (link proj sat (y := z) top)).2.2
      exact (MaximumLaws.functional_iff sem.tables onP num).mpr
        fun x => sub x (sem.tables.vocabulary.classes.thing.2 x)
    contradiction
  obtain ⟨⟨u,q,b,n⟩,hu,⟨v,f,d,m⟩,hv,hit⟩ := extra
  have den : denotTerm i a v.toTerm = denotSubject i a v := by cases v <;> rfl
  have ⟨onU,numU⟩ := CardinalityInput.read proj sat sem cover hu
  have ⟨onV,numV⟩ := CardinalityInput.read proj sat sem cover hv
  simp only [comparePair,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq] at hit
  split at hit
  · rename_i cond
    obtain ⟨⟨lb,ub⟩,gt⟩ := cond
    split at hit
    · rename_i eq
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨rfl,ok⟩ := eq
      simp only [TripleHolds,den]
      cases b <;> cases d <;> simp [dual] at ok
      · subst n
        exact CardinalityConflict.complement sem.tables onU numU onV numV
      · obtain ⟨rfl,rfl⟩ := ok
        exact CardinalityConflict.complement_zero sem.tables onU numU onV numV
    split at hit
    · rename_i route
      obtain rfl := List.mem_singleton.mp hit
      simp only [TripleHolds,den]
      apply CardinalityConflict.disjoint_sub sem.tables (b := b) (d := d) _ _ _
        onU numU onV numV gt
      · cases b <;> first | contradiction | simp
      · cases d <;> first | contradiction | simp
      · rcases route with rfl | sub
        · exact .inl rfl
        · exact .inr (link proj sat sub)
    contradiction
  contradiction

theorem clash_sound (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) (ok : clash xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  simp only [clash,Bool.and_eq_true] at ok
  refine ⟨AliasProjection.exists_compatible ok.1.1.2,?_⟩
  intro g pg proj consistent
  obtain ⟨v,i,l,p,embed,sem,cover,a,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  exact PointCheck.sound sem.tables ok.2 ⟨a,sound sem proj cover sat⟩

#print axioms links_congr
#print axioms clash_congr
#print axioms sound
#print axioms clash_sound
end L4Factoidal.OWL.RdfBased.CardinalityAugment
