/-
New-Feature-DisjointDataProperties-002 in third_party/testing/owl/all.rdf.
These tests relate the finite presentations to the RDF 2004 sets from
DataGroupEntailmentTests. The fixture uses three occurrences of one
plain literal. The certificate also applies to other compatible readings
of its shared RDF term.
-/
import L4Factoidal.OWL.RdfBased.DataGroupModel
import L4Factoidal.OWL.RdfBased.DataGroupEntailmentTests

namespace L4Factoidal.OWL.RdfBased.DataGroupModelCheck.Tests
open L4Factoidal.RDF Spec2004 RL
open DataGroupEntailment.DisjointDataProperties002
open VocabularyTables (owlOntology)

private def rows (n : GroupGraph.Labels) (kind a b c : WfIri) : List Triple :=
  [⟨.bnode n.ontology,rdfType,.iri owlOntology⟩,
   ⟨.bnode n.group,rdfType,.iri kind⟩,
   ⟨.bnode n.group,owlMembers,.bnode n.head⟩,
   ⟨.bnode n.head,rdfFirst,.iri a⟩,
   ⟨.bnode n.head,rdfRest,.bnode n.middle⟩,
   ⟨.bnode n.middle,rdfFirst,.iri b⟩,
   ⟨.bnode n.middle,rdfRest,.bnode n.last⟩,
   ⟨.bnode n.last,rdfFirst,.iri c⟩,
   ⟨.bnode n.last,rdfRest,.iri rdfNil⟩]

private def assertions : List Triple :=
  [⟨.iri name,rdfType,.iri owlDatatypeProperty⟩,
   ⟨.iri address,rdfType,.iri owlDatatypeProperty⟩,
   ⟨.iri zip,rdfType,.iri owlDatatypeProperty⟩,
   ⟨.iri peter,name,.literal (Literal.string "Peter Griffin")⟩,
   ⟨.iri griffin,address,.literal (Literal.string "Peter Griffin")⟩,
   ⟨.iri petre,zip,.literal (Literal.string "Peter Griffin")⟩]

private def properties := rows labels owlAllDisjointProperties name address zip
private def xs := properties ++ assertions
private def ys := rows labels owlAllDifferent peter griffin petre

private def fresh : GroupGraph.Labels := ⟨"O","D","A","B","C",by decide +kernel⟩

#guard check xs
#guard counter xs ys
#guard counter (xs.reverse ++ xs) (ys ++ ys.reverse)
#guard counter (rows fresh owlAllDisjointProperties name address zip ++ assertions) ys
#guard counter xs (rows fresh owlAllDifferent peter griffin petre)
#guard counter xs [⟨.bnode "new",rdfFirst,.iri peter⟩]
#guard check (⟨.iri peter,name,.literal (Literal.string "another")⟩ :: xs)
#guard check (⟨.iri griffin,address,.literal ⟨⟨"01",xsdInteger,none,none⟩,rfl⟩⟩ :: xs)
#guard !check properties
#guard !check assertions
#guard !check (⟨.iri peter,address,.literal (Literal.string "Peter Griffin")⟩ :: xs)
#guard !check (⟨.iri griffin,zip,.literal (Literal.string "Peter Griffin")⟩ :: xs)
#guard !check (⟨.iri peter,name,.literal ⟨⟨"bad",xsdInteger,none,none⟩,rfl⟩⟩ :: xs)
#guard !check (⟨.iri peter,name,.iri griffin⟩ :: xs)
#guard !check (⟨.bnode labels.head,rdfRest,.bnode labels.head⟩ :: xs)
#guard !check (⟨.iri name,owlEquivalentProperty,.iri address⟩ :: xs)
#guard !counter xs properties
#guard !counter xs [⟨.bnode "new",rdfFirst,.bnode labels.head⟩]
#guard !counter xs [⟨.bnode "new",rdfFirst,.iri griffin⟩]
#guard !counter xs [⟨.bnode "new",rdfRest,.iri peter⟩]
#guard !counter xs (⟨.iri name,rdfFirst,.literal (Literal.string "v")⟩ :: ys)

/-- Presentation equivalence.
Says: the nine triples present the group with its actual blank nodes.
Does not say: different blank-node scopes can be combined. -/
private theorem rows_eq (n : GroupGraph.Labels) (kind a b c : WfIri) :
    GroupGraph.graph n kind a b c = .ofList (rows n kind a b c) := by
  apply GraphDen.ext
  intro t
  simp only [GroupGraph.graph,rows,GraphDen.mem_union,GraphDen.mem_singleton,
    GraphDen.mem_ofList,List.mem_cons,List.not_mem_nil,or_false,or_assoc]

/-- Resource syntax.
Says: the group component contains only resource objects.
Does not say: the entire premise is resource-only. -/
private theorem resources (kind a b c : WfIri) :
    GroupEntailment.Resources (GroupGraph.graph labels kind a b c) := by
  simp [GroupEntailment.Resources,GroupGraph.graph,or_imp,forall_and,GroupEntailment.ResourceIn]

/-- Projection domain.
Says: every premise object has an image in the shared term representation.
Does not say: the plain literal can be reconstructed from that image. -/
private theorem source_ok : source.Projectable := by
  intro t mem
  rcases mem with hg | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hg.choose
  all_goals exact True.intro

/-- Projection equality.
Says: the projection of the transcribed premise is precisely the checked graph.
Does not say: all preimages contain plain literals. -/
private theorem source_eq : source.project source_ok = .ofList xs := by
  have group_eq : (DataGroupEntailment.group labels name address zip).project
      (GroupEntailment.projectable (resources owlAllDisjointProperties name address zip)) =
      .ofList properties :=
    (GroupEntailment.project (resources owlAllDisjointProperties name address zip)).trans
      (rows_eq labels owlAllDisjointProperties name address zip)
  apply GraphDen.ext
  intro t
  rw [Graph2004.mem_project_iff,GraphDen.mem_ofList,xs,List.mem_append]
  constructor
  · rintro ⟨s,mem,rfl⟩
    generalize source_ok s mem = ok
    rcases mem with hg | rfl | rfl | rfl | rfl | rfl | rfl
    · left
      have seen : s.project ok ∈ GraphDen.ofList properties := by
        rw [← group_eq]
        exact Graph2004.mem_project_iff.mpr ⟨s,hg,rfl⟩
      exact seen
    all_goals right; simp [assertions,value,Statement.project,Object.project]
  · rintro (part | extra)
    · rw [← GraphDen.mem_ofList,← group_eq] at part
      obtain ⟨s,mem,rfl⟩ := Graph2004.mem_project_iff.mp part
      exact ⟨s,.inl mem,rfl⟩
    simp only [assertions,List.mem_cons,List.not_mem_nil,or_false] at extra
    rcases extra with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨.iri name,rdfType,.iri owlDatatypeProperty⟩,.inr (.inl rfl),rfl⟩
    · exact ⟨⟨.iri address,rdfType,.iri owlDatatypeProperty⟩,.inr (.inr (.inl rfl)),rfl⟩
    · exact ⟨⟨.iri zip,rdfType,.iri owlDatatypeProperty⟩,.inr (.inr (.inr (.inl rfl))),rfl⟩
    · exact ⟨⟨.iri peter,name,value⟩,.inr (.inr (.inr (.inr (.inl rfl)))),rfl⟩
    · exact ⟨⟨.iri griffin,address,value⟩,.inr (.inr (.inr (.inr (.inr (.inl rfl))))),rfl⟩
    · exact ⟨⟨.iri petre,zip,value⟩,.inr (.inr (.inr (.inr (.inr (.inr rfl))))),rfl⟩

/-- Projection equality.
Says: the checked goal includes all nine statements of the conclusion.
Does not say: satisfaction of its list follows from pairwise inequality. -/
private theorem goal_eq : goal.project
    (GroupEntailment.projectable (resources owlAllDifferent peter griffin petre)) =
    .ofList ys :=
  (GroupEntailment.project (resources owlAllDifferent peter griffin petre)).trans
    (rows_eq labels owlAllDifferent peter griffin petre)

/-- Counterexample at the joint datatype map.
Says: the complete premise is consistent and fails to entail the complete goal.
Does not say: the same holds with the sequence comprehension condition from Table 8.1. -/
theorem case002 {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (reading : Reading) (multiple : Bool) :
    let D := JointDatatypes.rdf o AliasJoint.admitted
      (fun t => AliasProjection.language t = true) reading
    Rdf2004.Consistent D multiple (· = source) ∧ ¬ Rdf2004.Entails D multiple (· = source) (· = goal) := by
  have ok : counter xs ys = true := by decide +kernel
  have result := (refutation xml reading multiple ok).2.2 _ _ source_eq _ _ goal_eq
  exact result.2.2

#print axioms rows_eq
#print axioms resources
#print axioms source_ok
#print axioms source_eq
#print axioms goal_eq
#print axioms case002
end L4Factoidal.OWL.RdfBased.DataGroupModelCheck.Tests
