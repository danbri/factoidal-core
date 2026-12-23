/-
The Approved bnode2somevaluesfrom example in the OWL 2 test suite.
Compare the normative reading of §§4–5 with an extra hypothesis
from informative Table 8.4. The graphs below are transcriptions.
-/
import L4Factoidal.OWL.RdfBased.AliasJointData
import L4Factoidal.OWL.RdfBased.ComprehensionScope

namespace L4Factoidal.OWL.RdfBased.RestrictionWitnessTests
open L4Factoidal.RDF Spec2004 RL VocabularyTables Comprehension

private def a : WfIri := ⟨"http://example.org/a",rfl⟩
private def q : WfIri := ⟨"http://example.org/p",rfl⟩

private def header : Statement := ⟨.bnode "o",rdfType,.iri owlOntology⟩
private def prop : Statement := ⟨.iri q,rdfType,.iri owlObjectProperty⟩
private def thing : Statement := ⟨.iri a,rdfType,.iri owlThing⟩
private def edge : Statement := ⟨.iri a,q,.bnode "x"⟩
private def member : Statement := ⟨.iri a,rdfType,.bnode "r"⟩
private def restriction : Statement := ⟨.bnode "r",rdfType,.iri owlRestriction⟩
private def on : Statement := ⟨.bnode "r",owlOnProperty,.iri q⟩
private def someEdge : Statement := ⟨.bnode "r",owlSomeValuesFrom,.iri owlThing⟩

def source : Graph2004 := fun t => t = header ∨ t = prop ∨ t = thing ∨ t = edge
def goal : Graph2004 := fun t =>
  t = header ∨ t = prop ∨ t = thing ∨ t = member ∨ t = restriction ∨ t = on ∨ t = someEdge

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
    {i : RDF.Interp} {v : Vocabulary} {l : Assignment i} {p : Parameters i} {e : A → i.idom}

/-- The same ontology header can witness the conclusion. The new
anonymous restriction needs only the single-property someValuesFrom row. -/
theorem with_some_values
    (sem : Rdf2004.Interpretation D multiple v l p e)
    (row : SomeValuesRow i) (sat : Spec2004.Satisfies v l source) :
    Spec2004.Satisfies v l goal := by
  obtain ⟨cover,b,h⟩ := sat
  have ho : source header := .inl rfl
  have hq : source prop := .inr (.inl rfl)
  have ha : source thing := .inr (.inr (.inl rfl))
  have he : source edge := .inr (.inr (.inr rfl))
  have ip := (sem.tables.vocabulary.classes.objectProperty.2 _).mp
    (show icext i (i.iIri q) (i.iIri owlObjectProperty) from (h prop hq).2)
  obtain ⟨z,kind,instanceOf,someLink,link⟩ := some_instance_of_row sem.tables row ip
    (x := i.iIri a) (y := b "x") (h edge he).2
  let assign : BnodeAssignment i.idom := fun k => if k = "o" then b "o" else z
  refine ⟨?_,assign,?_⟩
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact cover _ ho
    · exact cover _ hq
    · exact cover _ ha
    · exact ⟨(cover _ ha).1,(cover _ ha).2.1,trivial⟩
    · exact ⟨trivial,(cover _ ha).2.1,sem.names.1 _ (by unfold Names.owl; decide +kernel)⟩
    · exact ⟨trivial,sem.names.1 _ (by unfold Names.owl; decide +kernel),(cover _ hq).1⟩
    · exact ⟨trivial,sem.names.1 _ (by unfold Names.owl; decide +kernel),(cover _ ha).2.2⟩
  · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h _ ho
    · exact h _ hq
    · exact h _ ha
    · exact ⟨(h _ ha).1,instanceOf⟩
    · exact ⟨(h _ ha).1,kind⟩
    · exact ⟨sem.rdf.properties _ _ _ link,link⟩
    · exact ⟨sem.rdf.properties _ _ _ someLink,someLink⟩

/-- This conditional entailment uses no other comprehension row. -/
theorem some_values_entails :
    EntailsWith (· = .someValues) D multiple (· = source) (· = goal) := by
  rintro v i l p e sem ext sat _ rfl
  exact with_some_values sem (ext _ rfl) (sat _ rfl)

/-- The original full-table hypothesis is inconsistent with Definition
4.2. The row-specific result above gives the relevant implication. -/
theorem with_comprehension (sem : Rdf2004.Interpretation D multiple v l p e)
    (extra : RestrictionsAt v l p.numbers) (sat : Spec2004.Satisfies v l source) :
    Spec2004.Satisfies v l goal :=
  with_some_values sem extra.2.someValues sat

private theorem src : source.Projectable := by
  rintro _ (rfl | rfl | rfl | rfl) <;> exact True.intro

private def xs : List Triple := [header.project trivial,prop.project trivial,thing.project trivial,
  edge.project trivial]

private theorem src_eq : source.project src = .ofList xs := by
  apply GraphDen.ext
  intro t
  simp only [Graph2004.mem_project_iff,GraphDen.mem_ofList,xs,List.mem_cons,List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨_,rfl | rfl | rfl | rfl,rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨header,.inl rfl,rfl⟩
    · exact ⟨prop,.inr (.inl rfl),rfl⟩
    · exact ⟨thing,.inr (.inr (.inl rfl)),rfl⟩
    · exact ⟨edge,.inr (.inr (.inr rfl)),rfl⟩

private def plan : AliasSearch.Plan := ⟨fun _ => owlTopObjectProperty,fun _ => owlThing⟩

-- The executable search also finds a certificate for the same graphs.
private def ys : List Triple := [header.project trivial,prop.project trivial,thing.project trivial,
  member.project trivial,restriction.project trivial,on.project trivial,someEdge.project trivial]

#guard AliasJointData.counter xs ys

/-- Supply an explicit assignment so that the kernel proof does
not depend on any bound or ordering in the search. -/
theorem without_comprehension {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
    Rdf2004.Consistent D multiple (· = source) ∧ ¬ Rdf2004.Entails D multiple (· = source) (· = goal) :=
by
  intro D
  have valid : source.Valid D.syntaxRules := AliasProjection.valid_compatible
    (fun _ h => .inr h) (fun _ h => h) (by decide +kernel) src_eq
  have read : Model.Carrier.Readable D source :=
    ProjectedLiterals.readable _ _ _ _ (by decide +kernel) src_eq
  obtain ⟨v,i,l,p,e,⟨sem,sat⟩,missing⟩ := AliasJointData.of_assignment (multiple := multiple)
    pair AliasJoint.vocabulary src_eq valid read (plan := plan) (by decide +kernel)
  refine ⟨Rdf2004.consistent_singleton.mpr ⟨v,i,l,p,e,sem,sat⟩,?_⟩
  intro ent
  obtain ⟨_,b,holds⟩ := ent v i l p e sem (by rintro _ rfl; exact sat) _ rfl
  have asserted : goal on := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  exact missing (b "r") (i.iIri q) (holds on asserted).2

#print axioms with_some_values
#print axioms some_values_entails
#print axioms with_comprehension
#print axioms without_comprehension
end L4Factoidal.OWL.RdfBased.RestrictionWitnessTests
