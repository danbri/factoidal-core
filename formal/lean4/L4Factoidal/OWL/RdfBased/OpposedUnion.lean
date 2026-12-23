/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5 and Tables 5.4,
5.6, 5.9 and 8.1 (informative).
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
RDF Semantics (2004), §§1.4–1.5.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

The extension of a union can be fixed even if no resource denotes
a list of its operands. The RDF graph asserting the union also asks
for that list and a witness for an anonymous ontology declaration.
-/
import L4Factoidal.OWL.RdfBased.OpposedLaws
import L4Factoidal.OWL.RdfBased.OntologyHeader
import L4Factoidal.OWL.RdfBased.Comprehension

namespace L4Factoidal.OWL.RdfBased.OpposedUnion
open L4Factoidal.RDF Spec2004 RL
open VocabularyTables (owlOntology)
open OntologyHeader (HasOntology)

/-- One property supplies both restrictions in this pair. Other
pairs may use other properties. No distinctness is imposed. -/
def Pair (i : RDF.Interp) (c a na : i.idom) : Prop :=
  ∃ allR someR q,
    i.iext (i.iIri owlEquivalentClass) na allR ∧
    i.iext (i.iIri owlEquivalentClass) a someR ∧
    i.iext (i.iIri owlOnProperty) allR q ∧
    i.iext (i.iIri owlAllValuesFrom) allR c ∧
    i.iext (i.iIri owlOnProperty) someR q ∧
    i.iext (i.iIri owlSomeValuesFrom) someR (i.iIri owlThing)

/-- An existing empty class, three pairs of restrictions, and an
intersection of the two universal restrictions. OpposedLaws.bounds
is one way of establishing the empty class condition. -/
def Construction (i : RDF.Interp) (u a b : i.idom) : Prop :=
  ∃ c nu na nb s,
    i.iext (i.iIri owlEquivalentClass) c (i.iIri owlNothing) ∧
    Pair i c u nu ∧ Pair i c a na ∧ Pair i c b nb ∧
    SeqIs i s [na,nb] ∧ i.iext (i.iIri owlIntersectionOf) nu s

variable {i : RDF.Interp} {p : Parameters i} {u a b : i.idom}

/-- Semantic consequence.
Says: the three classes have the union extension pointwise, and every
sequence of the two operands gives the corresponding union assertion.
Does not say: such a sequence exists in the interpretation. -/
theorem consequences (h : SemanticTables i p) (given : Construction i u a b) :
    icext i u (i.iIri owlClass) ∧ icext i a (i.iIri owlClass) ∧ icext i b (i.iIri owlClass) ∧
    (∀ x, icext i x u ↔ icext i x a ∨ icext i x b) ∧
    ∀ t, SeqIs i t [a,b] → i.iext (i.iIri owlUnionOf) u t := by
  obtain ⟨c,nu,na,nb,s,empty,pu,pa,pb,seq,meet⟩ := given
  have pair {x nx} (d : Pair i c x nx) : i.iext (i.iIri owlComplementOf) nx x := by
    obtain ⟨_,_,_,ay,ez,onU,allU,onV,someV⟩ := d
    exact OpposedLaws.complement h empty ay ez onU allU onV someV
  have cls {x nx} (e : i.iext (i.iIri owlComplementOf) nx x) :
      icext i x (i.iIri owlClass) :=
    (h.vocabulary.classes.cls.2 _).mpr ((h.boolean.complementOf _ _).mp e).2.1
  have cu := pair pu
  have ca := pair pa
  have cb := pair pb
  exact ⟨cls cu,cls ca,cls cb,OpposedLaws.union_extension h ca cb cu seq meet,
    fun _ read => ((OpposedLaws.union_iff h ca cb cu seq meet).mpr read).2⟩

/-- The three labels in the target graph are distinct. Their denotations
may coincide in a model and place no constraints on premise labels. -/
structure Labels where
  header : BNodeId
  head : BNodeId
  tail : BNodeId
  fresh : [header,head,tail].Nodup

def goal (n : Labels) (union left right : WfIri) : Graph2004 := fun t =>
  t = ⟨.bnode n.header,rdfType,.iri owlOntology⟩ ∨
  t = ⟨.iri union,rdfType,.iri owlClass⟩ ∨
  t = ⟨.iri left,rdfType,.iri owlClass⟩ ∨
  t = ⟨.iri right,rdfType,.iri owlClass⟩ ∨
  t = ⟨.iri union,owlUnionOf,.bnode n.head⟩ ∨
  t = ⟨.bnode n.head,rdfFirst,.iri left⟩ ∨
  t = ⟨.bnode n.head,rdfRest,.bnode n.tail⟩ ∨
  t = ⟨.bnode n.tail,rdfFirst,.iri right⟩ ∨
  t = ⟨.bnode n.tail,rdfRest,.iri rdfNil⟩

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
    {v : Vocabulary} {l : Assignment i} {embed : A → i.idom}
    (sem : Rdf2004.Interpretation D multiple v l p embed)
    (n : Labels) {union left right : WfIri}

include sem

/-- Vocabulary coverage.
Says: the named classes suffice for coverage of the entire target.
Does not say: vocabulary membership entails any class assertion. -/
theorem covered (hu : v.iri union) (ha : v.iri left) (hb : v.iri right) :
    v.Covers (goal n union left right) := by
  have ty := sem.rdf.names rdfType (.inl (by decide))
  have cls := sem.names.1 owlClass (by unfold Names.owl; decide +kernel)
  have first := sem.rdf.names rdfFirst (.inl (by decide +kernel))
  have rest := sem.rdf.names rdfRest (.inl (by decide +kernel))
  unfold goal
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨trivial,ty,sem.names.1 owlOntology (by unfold Names.owl; decide +kernel)⟩
  · exact ⟨hu,ty,cls⟩
  · exact ⟨ha,ty,cls⟩
  · exact ⟨hb,ty,cls⟩
  · exact ⟨hu,sem.names.1 owlUnionOf (by unfold Names.owl; decide +kernel),trivial⟩
  · exact ⟨trivial,first,ha⟩
  · exact ⟨trivial,rest,trivial⟩
  · exact ⟨trivial,first,hb⟩
  · exact ⟨trivial,rest,sem.rdf.names rdfNil (.inl (by decide +kernel))⟩

/-- Satisfaction criterion.
Says: given the construction, the complete graph requires precisely
coverage, a member of IX and an ordered sequence of the original classes.
Does not say: a reading of the intersection list supplies that sequence. -/
theorem goal_iff (given : Construction i (i.iIri union) (i.iIri left) (i.iIri right)) :
    Spec2004.Satisfies v l (goal n union left right) ↔
      v.iri union ∧ v.iri left ∧ v.iri right ∧ HasOntology i ∧
      ∃ s, SeqIs i s [i.iIri left,i.iIri right] := by
  constructor
  · rintro ⟨cov,f,sat⟩
    unfold Vocabulary.Covers at cov
    unfold goal at cov sat
    simp only [or_imp,forall_and,forall_eq] at cov sat
    obtain ⟨_,hu,ha,hb,_⟩ := cov
    obtain ⟨header,_,_,_,_,first,rest,second,last⟩ := sat
    exact ⟨hu.1,ha.1,hb.1,⟨f n.header,header.2⟩,f n.head,
      f n.tail,first.2,rest.2,i.iIri rdfNil,second.2,last.2,rfl⟩
  · rintro ⟨hu,ha,hb,⟨o,header⟩,s,read⟩
    obtain ⟨tu,ta,tb,_,recognise⟩ := consequences sem.tables given
    have edge := recognise s read
    simp only [SeqIs] at read
    obtain ⟨t,first,rest,_,second,last,rfl⟩ := read
    have ne := n.fresh
    simp [List.nodup_cons] at ne
    obtain ⟨⟨oh,ot⟩,ht⟩ := ne
    let assign : BnodeAssignment i.idom := fun k =>
      if n.header = k then o else if n.head = k then s else t
    refine ⟨covered sem n hu ha hb,assign,?_⟩
    simp only [goal,or_imp,forall_and,forall_eq]
    simp only [Holds,denotSubject,Assignment.object,
      assign,oh,ot,ht,↓reduceIte]
    exact ⟨⟨sem.rdf.properties _ _ _ header,header⟩,
      ⟨sem.rdf.properties _ _ _ tu,tu⟩,⟨sem.rdf.properties _ _ _ ta,ta⟩,
      ⟨sem.rdf.properties _ _ _ tb,tb⟩,⟨sem.rdf.properties _ _ _ edge,edge⟩,
      ⟨sem.rdf.properties _ _ _ first,first⟩,⟨sem.rdf.properties _ _ _ rest,rest⟩,
      ⟨sem.rdf.properties _ _ _ second,second⟩,⟨sem.rdf.properties _ _ _ last,last⟩⟩

/-- Satisfaction criterion.
Says: with the three names in scope and an existing ontology, only
the ordered sequence obligation remains.
Does not say: all interpretations provide a sequence for every pair. -/
theorem witness_iff (hu : v.iri union) (ha : v.iri left) (hb : v.iri right)
    (header : HasOntology i) (given : Construction i (i.iIri union) (i.iIri left) (i.iIri right)) :
    Spec2004.Satisfies v l (goal n union left right) ↔
      ∃ s, SeqIs i s [i.iIri left,i.iIri right] :=
  (goal_iff sem n given).trans
    ⟨fun h => h.2.2.2.2,fun read => ⟨hu,ha,hb,header,read⟩⟩

/-- Conditional consequence.
Says: the sequence condition in informative Table 8.1 suffices in
addition to these hypotheses. No Boolean comprehension is needed.
Does not say: Table 8.1 is imposed by Definition 4.2. -/
theorem with_sequences (hu : v.iri union) (ha : v.iri left) (hb : v.iri right)
    (header : HasOntology i) (given : Construction i (i.iIri union) (i.iIri left) (i.iIri right))
    (seq : Comprehension.Sequences i) : Spec2004.Satisfies v l (goal n union left right) :=
  (witness_iff sem n hu ha hb header given).mpr (seq _)

/-- A syntactic witness within a premise graph. Additional statements
on these same nodes are allowed. -/
structure PairIn (g : Graph2004) (c a na : WfIri) where
  property : WfIri
  allNode : BNodeId
  someNode : BNodeId
  allClass : g ⟨.iri na,owlEquivalentClass,.bnode allNode⟩
  someClass : g ⟨.iri a,owlEquivalentClass,.bnode someNode⟩
  allOn : g ⟨.bnode allNode,owlOnProperty,.iri property⟩
  allEmpty : g ⟨.bnode allNode,owlAllValuesFrom,.iri c⟩
  someOn : g ⟨.bnode someNode,owlOnProperty,.iri property⟩
  someThing : g ⟨.bnode someNode,owlSomeValuesFrom,.iri owlThing⟩

/-- Sufficient statements for a union construction. The interpretation
of each of the two typed objects is a separate semantic hypothesis. -/
structure Description (g : Graph2004) (union left right : WfIri) where
  header : Subject
  c : WfIri
  lowerNode : BNodeId
  upperNode : BNodeId
  property : WfIri
  lower : Typed
  upper : Typed
  nu : WfIri
  na : WfIri
  nb : WfIri
  head : BNodeId
  tail : BNodeId
  ontology : g ⟨header,rdfType,.iri owlOntology⟩
  leftSub : g ⟨.iri c,rdfsSubClassOf,.bnode lowerNode⟩
  rightSub : g ⟨.iri c,rdfsSubClassOf,.bnode upperNode⟩
  leftOn : g ⟨.bnode lowerNode,owlOnProperty,.iri property⟩
  rightOn : g ⟨.bnode upperNode,owlOnProperty,.iri property⟩
  min : g ⟨.bnode lowerNode,owlMinCardinality,.typed lower⟩
  max : g ⟨.bnode upperNode,owlMaxCardinality,.typed upper⟩
  unionPair : PairIn g c union nu
  leftPair : PairIn g c left na
  rightPair : PairIn g c right nb
  meet : g ⟨.iri nu,owlIntersectionOf,.bnode head⟩
  first : g ⟨.bnode head,rdfFirst,.iri na⟩
  rest : g ⟨.bnode head,rdfRest,.bnode tail⟩
  second : g ⟨.bnode tail,rdfFirst,.iri nb⟩
  last : g ⟨.bnode tail,rdfRest,.iri rdfNil⟩

variable {g : Graph2004} (sat : Spec2004.Satisfies v l g)
    (desc : Description g union left right) {m k : Nat}
    (low : l.typed desc.lower = p.numbers.value m)
    (high : l.typed desc.upper = p.numbers.value k) (excess : k < m)
include sat low high excess

/-- Interpretation lemma.
Says: all required edges in the source share one blank-node assignment,
which supplies the ontology, ordered intersection and paired restrictions.
Does not say: such an assignment exists without the satisfaction hypothesis. -/
theorem from_source :
    v.iri union ∧ v.iri left ∧ v.iri right ∧ HasOntology i ∧
    Construction i (i.iIri union) (i.iIri left) (i.iIri right) := by
  obtain ⟨cov,f,holds⟩ := sat
  have pair {x nx} (d : PairIn g desc.c x nx) : Pair i (i.iIri desc.c) (i.iIri x) (i.iIri nx) :=
    ⟨f d.allNode,f d.someNode,i.iIri d.property,(holds _ d.allClass).2,(holds _ d.someClass).2,
      (holds _ d.allOn).2,(holds _ d.allEmpty).2,(holds _ d.someOn).2,(holds _ d.someThing).2⟩
  have minEdge : i.iext (i.iIri owlMinCardinality) (f desc.lowerNode) (p.numbers.value m) := by
    rw [← low]
    exact (holds _ desc.min).2
  have maxEdge : i.iext (i.iIri owlMaxCardinality) (f desc.upperNode) (p.numbers.value k) := by
    rw [← high]
    exact (holds _ desc.max).2
  have empty := OpposedLaws.bounds sem.tables (b := .minimum) (d := .maximum)
    (c := i.iIri desc.c) (u := f desc.lowerNode) (v := f desc.upperNode)
    (q := i.iIri desc.property) (f := i.iIri desc.property)
    (holds _ desc.leftSub).2 (holds _ desc.rightSub).2 (.inl rfl) (.inl rfl) (.inl rfl)
    (holds _ desc.leftOn).2 minEdge (holds _ desc.rightOn).2 maxEdge excess
  exact ⟨(cov _ desc.unionPair.someClass).1,(cov _ desc.leftPair.someClass).1,
    (cov _ desc.rightPair.someClass).1,⟨denotSubject i f desc.header,(holds _ desc.ontology).2⟩,
    i.iIri desc.c,i.iIri desc.nu,i.iIri desc.na,i.iIri desc.nb,f desc.head,empty,
    pair desc.unionPair,pair desc.leftPair,pair desc.rightPair,
    ⟨f desc.tail,(holds _ desc.first).2,(holds _ desc.rest).2,
      i.iIri rdfNil,(holds _ desc.second).2,(holds _ desc.last).2,rfl⟩,
    (holds _ desc.meet).2⟩

/-- Graph consequence criterion.
Says: for a premise model with the stated numeric meanings, the
nine-statement goal holds exactly when the two operands have a sequence.
Does not say: the ordered list of their complements is that sequence. -/
theorem source_iff :
    Spec2004.Satisfies v l (goal n union left right) ↔
      ∃ s, SeqIs i s [i.iIri left,i.iIri right] := by
  obtain ⟨hu,ha,hb,header,given⟩ := from_source sem sat desc low high excess
  exact witness_iff sem n hu ha hb header given

#print axioms from_source
#print axioms source_iff
#print axioms consequences
#print axioms covered
#print axioms goal_iff
#print axioms witness_iff
#print axioms with_sequences
end L4Factoidal.OWL.RdfBased.OpposedUnion
