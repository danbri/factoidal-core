/-
Controls for a ternary disjoint-class assertion. No blank node
in the goal is identified with one from the premise by its spelling.
-/
import L4Factoidal.OWL.RdfBased.TernaryListModel
import L4Factoidal.OWL.RdfBased.GroupGraphTransfer

namespace L4Factoidal.OWL.RdfBased.TernaryListCheck.Tests
open L4Factoidal.RDF RL
open SharedRestrictionCheck (graph2004)

private def a : WfIri := ⟨"urn:a",rfl⟩
private def b : WfIri := ⟨"urn:b",rfl⟩
private def c : WfIri := ⟨"urn:c",rfl⟩
private def x : WfIri := ⟨"urn:x",rfl⟩

private def group : List Triple :=
  [⟨.bnode "g",rdfType,.iri owlAllDisjointClasses⟩,
   ⟨.bnode "g",owlMembers,.bnode "h"⟩,
   ⟨.bnode "h",rdfFirst,.iri a⟩,⟨.bnode "h",rdfRest,.bnode "t"⟩,
   ⟨.bnode "t",rdfFirst,.iri b⟩,⟨.bnode "t",rdfRest,.bnode "u"⟩,
   ⟨.bnode "u",rdfFirst,.iri c⟩,⟨.bnode "u",rdfRest,.iri rdfNil⟩]

private def header : Triple := ⟨.bnode "ontology",rdfType,.iri VocabularyTables.owlOntology⟩
private def decl (k : WfIri) : Triple := ⟨.iri k,rdfType,.iri owlClass⟩
private def instanceOf (k : WfIri) : Triple := ⟨.iri x,rdfType,.iri k⟩
private def premise := header :: decl a :: decl b :: decl c :: instanceOf a :: group

private def outside (y : BNodeId) (k : WfIri) : List Triple :=
  [⟨.iri x,rdfType,.bnode y⟩,⟨.bnode y,rdfType,.iri owlClass⟩,
   ⟨.bnode y,owlComplementOf,.iri k⟩]
private def goal := header :: decl b :: decl c :: (outside "h" b ++ outside "other" c)

#guard check group
#guard check premise
#guard check (premise.reverse ++ premise)
#guard !check (instanceOf b :: premise)
#guard !check (⟨.bnode "t",rdfFirst,.iri a⟩ :: premise)
#guard !check (⟨.bnode "t",rdfRest,.bnode "t"⟩ :: premise)
#guard !check (group.drop 2)

#guard counter premise goal
#guard counter (premise ++ premise.reverse) (goal.reverse ++ goal)
#guard counter premise (outside "fresh" b)
#guard !counter premise (outside "fresh" c)
#guard !counter premise [⟨.bnode "h",owlComplementOf,.bnode "t"⟩]
#guard !counter premise [⟨.bnode "h",owlDisjointWith,.iri b⟩]
#guard !counter (instanceOf b :: premise) goal

private def nodes : GroupGraph.Labels :=
  ⟨"ontology","g","h","t","u",by decide⟩

/-- The executable fixture presents the complete premise as a set of
triples. Its list order is given by rdf:first and rdf:rest alone. -/
theorem exact_premise :
    GraphDen.ofList premise = DisjointConclusion.premise nodes x a b c := by
  refine GraphDen.ext fun t => ?_
  change t ∈ premise ↔ t ∈ DisjointConclusion.premise nodes x a b c
  simp [premise,header,decl,instanceOf,group,DisjointConclusion.premise,GroupGraph.graph,
    nodes,or_comm,or_left_comm,or_assoc]

/-- Reordering assertions about a blank node leaves the goal unchanged. -/
theorem exact_goal :
    GraphDen.ofList goal = DisjointConclusion.graph x b c "ontology" "h" "other" := by
  refine GraphDen.ext fun t => ?_
  change t ∈ goal ↔ (DisjointConclusion.graph x b c "ontology" "h" "other").holds t
  simp [goal,header,decl,outside,DisjointConclusion.graph,or_comm,or_left_comm,or_assoc]

theorem same_graph (xs ys : List Triple) :
    check (xs.reverse ++ xs) = check xs ∧
    counter (xs.reverse ++ xs) (ys ++ ys.reverse) = counter xs ys :=
  ⟨check_congr (fun _ => by simp),counter_congr (fun _ => by simp) (fun _ => by simp)⟩

open Model.Expanded in
/-- The very interpretation that lacks a complement satisfies
both negative membership facts about the individual. -/
theorem excluded {M : Family} (lit : WfLiteral → U M) :
    ¬ icext (ClassList.interp lit) (cls 4) (cls 1) ∧
    ¬ icext (ClassList.interp lit) (cls 4) (cls 5) :=
  TernaryDisjoint.excludes_both (SeparatedClasses.disjoint3 lit) (ClassList.isClass lit 4)

set_option maxHeartbeats 3000000 in
theorem counterexample {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool) :
    ¬ Rdf2004.Entails (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 premise (by decide +kernel)) (· = graph2004 goal (by decide +kernel)) :=
  nonentailment xml tag r multiple _ _ (by decide +kernel)

/-- Table 8.2 suffices on these exact graphs. The normative
countermodel uses the very same datatype and tuple options. -/
theorem boolean_assumption {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool) :
    let D := JointDatatypes.rdf o AliasJoint.admitted tag r
    let P := (· = graph2004 premise (by decide +kernel))
    let Q := (· = graph2004 goal (by decide +kernel))
    ¬ Rdf2004.Entails D multiple P Q ∧
      Comprehension.EntailsWith (· = .booleans) D multiple P Q := by
  dsimp only
  refine ⟨counterexample xml tag r multiple,?_⟩
  have src : graph2004 premise (by decide +kernel) =
      GroupEntailment.disjointPremise nodes x a b c :=
    SharedRestrictionCheck.group_graph exact_premise
  have dst : graph2004 goal (by decide +kernel) =
      GroupEntailment.disjointConclusion x b c "ontology" "h" "other" :=
    SharedRestrictionCheck.group_graph exact_goal
  rw [src,dst]
  exact GroupEntailment.with_booleans nodes x a b c (by decide) (by decide) (by decide) rfl

#print axioms exact_premise
#print axioms exact_goal
#print axioms same_graph
#print axioms excluded
#print axioms counterexample
#print axioms boolean_assumption
end L4Factoidal.OWL.RdfBased.TernaryListCheck.Tests
