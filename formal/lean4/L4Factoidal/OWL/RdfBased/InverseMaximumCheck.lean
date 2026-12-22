/-
A sufficient inconsistency test for an enumerated range equivalent to
a maximum on the inverse property. The proof covers every projectable
RDF 2004 preimage. In particular all blank nodes share one assignment
and list elements are taken from the original graph, with no assumption
that it is resource-only.
-/
import L4Factoidal.OWL.RdfBased.InverseMaximum
import L4Factoidal.OWL.RdfBased.EnumerationCheck
import L4Factoidal.OWL.RdfBased.MaximumNumerals
import L4Factoidal.OWL.RdfBased.AliasProjection
import L4Factoidal.OWL.RdfBased.ProjectedSequence

namespace L4Factoidal.OWL.RdfBased.InverseMaximumCheck
open L4Factoidal.RDF Spec2004 RL

/-- Guess the natural number without searching up to its value.
MaximumNumerals.checkTerm separately checks the datatype, spelling
and exact numeric equality. -/
private def candidate : Term → Nat
  | .literal w =>
    match DS.Numeric.readLexical w.val.datatype w.val.lexicalForm with
    | some q => q.num.toNat
    | none => 0
  | _ => 0

private def eitherWay (xs : List Triple) (a : Subject) (q : WfIri) (b : Subject) : Bool :=
  decide ((⟨a,q,b.toTerm⟩ : Triple) ∈ xs) || decide ((⟨b,q,a.toTerm⟩ : Triple) ∈ xs)

private def resource (o : Term) (test : Subject → Bool) : Bool := o.toSubject?.any test

private theorem resource_iff (o : Term) (test : Subject → Bool) :
    resource o test = true ↔ ∃ s, o = s.toTerm ∧ test s = true := by
  have eq (s : Subject) : o.toSubject? = some s ↔ o = s.toTerm := by
    cases o <;> cases s <;> simp [Term.toSubject?,Subject.toTerm]
  simp only [resource,Option.any_eq_true,eq]

private def scan (xs : List Triple) : Bool :=
  xs.any fun m => m.p == owlMaxCardinality && MaximumNumerals.checkTerm m.o (candidate m.o) &&
    xs.any fun e => e.p == owlOneOf && eitherWay xs e.s owlEquivalentClass m.s &&
      xs.any fun r => r.p == rdfsRange && r.o == e.s.toTerm &&
        xs.any fun t => t.s == m.s && t.p == owlOnProperty && resource t.o fun q =>
          eitherWay xs r.s owlInverseOf q && EnumerationCheck.hasReading xs e.o

/-- Accept only positive evidence. No graph consistency inference
follows from a negative search result. -/
def clash (xs : List Triple) : Bool :=
  xs.any (·.p == owlMaxCardinality) && xs.any (·.p == owlInverseOf) &&
    AliasProjection.compatible xs && scan xs

theorem clash_congr {xs ys : List Triple} (source : ∀ t, t ∈ xs ↔ t ∈ ys) :
    clash xs = clash ys := by
  have eq : GraphDen.ofList xs = .ofList ys := GraphDen.ext source
  apply Bool.eq_iff_iff.mpr
  simp only [clash,scan,eitherWay,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,
    resource_iff,decide_eq_true_eq,AliasProjection.compatible_congr source,source,
    EnumerationCheck.hasReading_iff,eq]

section
variable {i : RDF.Interp} {l : Assignment i} {α : BnodeAssignment i.idom}
  {g : Graph2004} {pg : g.Projectable} {xs : List Triple}
  (proj : g.project pg = .ofList xs) (sat : ∀ t, g t → Holds l α t)

include proj sat

private theorem link {s a : Subject} {q : WfIri}
    (hit : (⟨s,q,a.toTerm⟩ : Triple) ∈ xs) :
    i.iext (i.iIri q) (denotSubject i α s) (denotSubject i α a) := by
  rw [← GraphDen.mem_ofList,← proj] at hit
  obtain ⟨obj,ok,eq,edge⟩ := ProjectedSequence.edge sat hit
  rw [ProjectedSequence.resource (s := a) eq] at edge
  exact edge

private theorem symmetric {s a : Subject} {q : WfIri}
    (swap : ∀ u v, i.iext (i.iIri q) u v → i.iext (i.iIri q) v u)
    (hit : eitherWay xs s q a = true) :
    i.iext (i.iIri q) (denotSubject i α s) (denotSubject i α a) := by
  simp only [eitherWay,Bool.or_eq_true,decide_eq_true_eq] at hit
  exact hit.elim (link proj sat) (fun back => swap _ _ (link proj sat back))

private theorem maximum {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {v : Vocabulary} {p : Parameters i}
    {embed : JointDatatypes.Domain o → i.idom} {z : Subject} {u : Term} {n : Nat}
    (sem : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
    (cover : v.Covers g) (hit : (⟨z,owlMaxCardinality,u⟩ : Triple) ∈ xs)
    (number : MaximumNumerals.checkTerm u n = true) :
    i.iext (i.iIri owlMaxCardinality) (denotSubject i α z) (p.numbers.value n) := by
  rw [← GraphDen.mem_ofList,← proj,Graph2004.mem_project_iff] at hit
  obtain ⟨⟨s,q,obj⟩,ht,eq⟩ := hit
  have ⟨es,ep,eo⟩ := Triple.mk.inj eq
  rw [← es,← ep,← MaximumNumerals.term (a := α) sem (cover _ ht).2.2 eo number]
  exact (sat _ ht).2

end

theorem clash_sound (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) {xs : List Triple} (ok : clash xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  simp only [clash,Bool.and_eq_true] at ok
  obtain ⟨⟨_,compatible⟩,hit⟩ := ok
  refine ⟨AliasProjection.exists_compatible compatible,?_⟩
  intro g pg proj consistent
  obtain ⟨v,i,l,p,embed,sem,cover,α,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  simp only [scan,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,resource_iff,
    EnumerationCheck.hasReading_iff] at hit
  obtain ⟨⟨z,_,u⟩,bound,⟨rfl,number⟩,⟨c,_,head⟩,enum,⟨rfl,equiv⟩,
    ⟨f,_,_⟩,range,⟨rfl,rfl⟩,⟨_,_,_⟩,onProp,⟨rfl,rfl⟩,q,rfl,inv,es,read⟩ := hit
  rw [← GraphDen.mem_ofList,← proj] at enum
  rw [← proj] at read
  obtain ⟨obj,pobj,eq,edge⟩ := ProjectedSequence.edge sat enum
  obtain ⟨vs,_,seq⟩ := ProjectedSequence.sequence sat read obj pobj eq
  exact InverseMaximum.refute sem.tables
    (symmetric proj sat sem.tables.properties.condInverseOfSymmetric inv)
    (link proj sat range)
    (symmetric proj sat sem.tables.relations.equivalentClassSymmetric equiv)
    (link proj sat onProp) (maximum proj sat sem cover bound number) edge seq

#print axioms clash_congr
#print axioms clash_sound
end L4Factoidal.OWL.RdfBased.InverseMaximumCheck
