/-
Controls for the RDF reading of New-Feature-DisjointObjectProperties-002.
Disjoint properties with a common subject force distinct targets. The
full AllDifferent graph also requires a sequence of those targets.

The second example follows New-Feature-ObjectPropertyChain-BJP-004.
Including the chain [p,q] in p does not force transitivity of p.
-/
import L4Factoidal.OWL.RdfBased.RoleListModel
import L4Factoidal.OWL.RdfBased.GroupGraphTransfer
import L4Factoidal.OWL.RdfBased.TestInputs

namespace L4Factoidal.OWL.RdfBased.RoleListCheck.Tests
open L4Factoidal.RDF RL
open SharedRestrictionCheck (graph2004)

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def r : WfIri := ⟨"urn:r",rfl⟩
private def x : WfIri := ⟨"urn:x",rfl⟩
private def a : WfIri := ⟨"urn:a",rfl⟩
private def b : WfIri := ⟨"urn:b",rfl⟩
private def c : WfIri := ⟨"urn:c",rfl⟩

private def decl (u : WfIri) : Triple := ⟨.iri u,rdfType,.iri owlObjectProperty⟩
private def edge (u v : WfIri) : Triple := ⟨.iri x,u,.iri v⟩

private def premise : List Triple :=
  [⟨.bnode "source",rdfType,.iri VocabularyTables.owlOntology⟩,
   decl p,decl q,decl r,
   ⟨.bnode "roles",rdfType,.iri owlAllDisjointProperties⟩,
   ⟨.bnode "roles",owlMembers,.bnode "rp"⟩,
   ⟨.bnode "rp",rdfFirst,.iri p⟩,⟨.bnode "rp",rdfRest,.bnode "rq"⟩,
   ⟨.bnode "rq",rdfFirst,.iri q⟩,⟨.bnode "rq",rdfRest,.bnode "rr"⟩,
   ⟨.bnode "rr",rdfFirst,.iri r⟩,⟨.bnode "rr",rdfRest,.iri rdfNil⟩,
   edge p a,edge q b,edge r c]

private def targets (first : Term) : List Triple :=
  [⟨.bnode "result",rdfType,.iri VocabularyTables.owlOntology⟩,
   ⟨.bnode "targets",rdfType,.iri owlAllDifferent⟩,
   ⟨.bnode "targets",owlMembers,.bnode "ta"⟩,
   ⟨.bnode "ta",rdfFirst,first⟩,⟨.bnode "ta",rdfRest,.bnode "tb"⟩,
   ⟨.bnode "tb",rdfFirst,.iri b⟩,⟨.bnode "tb",rdfRest,.bnode "tc"⟩,
   ⟨.bnode "tc",rdfFirst,.iri c⟩,⟨.bnode "tc",rdfRest,.iri rdfNil⟩]

private def goal := targets (.iri a)
private def roles : GroupGraph.Labels := ⟨"source","roles","rp","rq","rr",by decide⟩
private def objects : GroupGraph.Labels := ⟨"result","targets","ta","tb","tc",by decide⟩

theorem exact_premise :
    GraphDen.ofList premise = DifferentConclusion.premise roles p q r x a b c := by
  refine GraphDen.ext fun t => ?_
  change t ∈ premise ↔ t ∈ DifferentConclusion.premise roles p q r x a b c
  simp [premise,decl,edge,DifferentConclusion.premise,GroupGraph.graph,
    roles,or_comm,or_left_comm,or_assoc]

theorem exact_goal : GraphDen.ofList goal = DifferentConclusion.graph objects a b c := by
  refine GraphDen.ext fun t => ?_
  change t ∈ goal ↔ t ∈ DifferentConclusion.graph objects a b c
  simp [goal,targets,DifferentConclusion.graph,GroupGraph.graph,objects,or_assoc]

/-- In any interpretation satisfying the premise and the relation
tables, the full goal is equivalent to existence of the sequence. -/
theorem reading_iff {i : RDF.Interp} (h : RelationTables i)
    (sat : GraphDen.Satisfies i (.ofList premise)) :
    GraphDen.Satisfies i (.ofList goal) ↔ ∃ s, SeqIs i s [i.iIri a,i.iIri b,i.iIri c] := by
  rw [exact_premise] at sat
  rw [exact_goal]
  exact DifferentConclusion.from_premise objects a b c h sat

#guard counter premise goal

-- Both p and q would relate x to a, contradicting their disjointness.
#guard !check (edge q a :: premise)
#guard !check (⟨.bnode "rq",rdfRest,.bnode "rq"⟩ :: premise)

-- A fresh existential target cannot be assumed to denote a.
#guard !counter premise (targets (.bnode "fresh"))

private def header : Triple := ⟨.bnode "ontology",rdfType,.iri VocabularyTables.owlOntology⟩
private def chain : List Triple :=
  [header,decl p,decl q,
   ⟨.iri p,owlPropertyChainAxiom,.bnode "first"⟩,
   ⟨.bnode "first",rdfFirst,.iri p⟩,⟨.bnode "first",rdfRest,.bnode "last"⟩,
   ⟨.bnode "last",rdfFirst,.iri q⟩,⟨.bnode "last",rdfRest,.iri rdfNil⟩,
   ⟨.iri a,q,.iri b⟩,⟨.iri b,q,.iri c⟩]

private def transitive (u : WfIri) : List Triple :=
  [header,decl u,⟨.iri u,rdfType,.iri owlTransitiveProperty⟩]

#guard chainCounter chain (transitive p)
#guard !chainCounter chain (transitive q)
#guard !chainCounter chain [header,decl p]
#guard !chainCounter chain [⟨.bnode "first",rdfType,.iri owlTransitiveProperty⟩]

theorem same_graph (xs ys : List Triple) :
    check (xs.reverse ++ xs) = check xs ∧
    counter (xs.reverse ++ xs) (ys ++ ys.reverse) = counter xs ys ∧
    chainCounter (xs.reverse ++ xs) (ys ++ ys.reverse) = chainCounter xs ys :=
  ⟨check_congr (fun _ => by simp),counter_congr (fun _ => by simp) (fun _ => by simp),
    refutes_congr .nontransitive (fun _ => by simp) (fun _ => by simp)⟩

set_option maxHeartbeats 3000000 in
theorem counterexample {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (reading : Spec2004.Reading) (multiple : Bool) :
    ¬ Rdf2004.Entails (JointDatatypes.rdf o AliasJoint.admitted tag reading) multiple
      (· = graph2004 premise (by decide +kernel)) (· = graph2004 goal (by decide +kernel)) :=
  nonentailment xml tag reading multiple _ _ (by decide +kernel)

/-- The same two RDF 2004 graphs and the same datatype map give
different entailment judgments when Table 8.1 is required. -/
theorem sequence_assumption {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (reading : Spec2004.Reading) (multiple : Bool) :
    let D := JointDatatypes.rdf o AliasJoint.admitted tag reading
    let P := (· = graph2004 premise (by decide +kernel))
    let Q := (· = graph2004 goal (by decide +kernel))
    ¬ Rdf2004.Entails D multiple P Q ∧
      Comprehension.EntailsWith (· = .sequences) D multiple P Q := by
  dsimp only
  refine ⟨counterexample xml tag reading multiple,?_⟩
  have src : graph2004 premise (by decide +kernel) =
      GroupEntailment.differentPremise roles p q r x a b c :=
    SharedRestrictionCheck.group_graph exact_premise
  have dst : graph2004 goal (by decide +kernel) =
      GroupEntailment.differentConclusion objects a b c :=
    SharedRestrictionCheck.group_graph exact_goal
  rw [src,dst]
  exact GroupEntailment.with_sequences roles objects p q r x a b c rfl

open Model.Expanded in
/-- In the non-conclusion graph the one fresh IRI can denote
owl:sameAs. Its extension is the identity relation. -/
private theorem transitive_model :
    CollectionWitness.Realises ⟨fun _ => owlSameAs,fun _ => owlThing⟩ (transitive p) := by
  intro M lit t ht
  simp only [GraphDen.mem_ofList,transitive,header,decl,List.mem_cons,List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ClassList.universal lit (cls 4)
  · exact ClassList.isProperty lit 11
  · exact (classOf lit 15 (prop 11)).mpr
      (by change (Model.ext 15).testBit 11 = true; decide +kernel)

set_option maxHeartbeats 3000000 in
/-- A negative test requires consistency of its non-conclusion graph
as well as failure of entailment from the premise. -/
theorem chain_valid {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (reading : Spec2004.Reading) (multiple : Bool) :
    Rdf2004.ValidReading (JointDatatypes.rdf o AliasJoint.admitted tag reading) multiple .negative
      (· = graph2004 chain (by decide +kernel))
      (· = graph2004 (transitive p) (by decide +kernel)) :=
  Rdf2004.valid_negative_iff.mpr
    ⟨refutation (why := .nontransitive) xml tag reading multiple _ _ (by decide +kernel),
      CollectionWitness.consistent xml AliasJoint.vocabulary _
        (AliasInput.valid (σ := (JointDatatypes.rdf o AliasJoint.admitted tag reading).syntaxRules)
          (fun _ h => .inr h) _ (by decide +kernel)) _ transitive_model⟩

#print axioms exact_premise
#print axioms exact_goal
#print axioms reading_iff
#print axioms same_graph
#print axioms counterexample
#print axioms sequence_assumption
#print axioms chain_valid
end L4Factoidal.OWL.RdfBased.RoleListCheck.Tests
