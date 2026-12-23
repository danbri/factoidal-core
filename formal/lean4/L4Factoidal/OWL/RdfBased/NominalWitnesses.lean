/-
OWL 2 RDF-Based Semantics (2012), informative Appendix 8, Tables
8.1, 8.3 and 8.4. These are additional existence hypotheses.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Appendix:_Comprehension_Conditions_.28Informative.29

The property consequences in NominalLaws follow from the normative
tables. Extending a conclusion with anonymous classes and collections
raises a separate witness question. Each proof supplies one assignment
for the entire graph. Neither argument establishes an unconditional
Definition 4.5 entailment or assumes the joint hypotheses have a model.
-/
import L4Factoidal.OWL.RdfBased.NominalLaws
import L4Factoidal.OWL.RdfBased.ComprehensionRestrictions

namespace L4Factoidal.OWL.RdfBased.NominalWitnesses
open L4Factoidal.RDF RL NominalLaws Comprehension

variable {i : RDF.Interp} {p : Parameters i} {ont : i.idom}
  {q a b c : WfIri}

/-- A property with an anonymous domain enumerating three resources. -/
def extendedDomain (q a b c : WfIri) : GraphDen :=
  ⟨fun t =>
    t = ⟨.bnode "ontology",rdfType,.iri VocabularyTables.owlOntology⟩ ∨
    t = ⟨.iri q,rdfType,.iri owlSymmetricProperty⟩ ∨
    t = ⟨.iri q,rdfsDomain,.bnode "class"⟩ ∨
    t = ⟨.bnode "class",rdfType,.iri owlClass⟩ ∨
    t = ⟨.bnode "class",owlOneOf,.bnode "head"⟩ ∨
    t = ⟨.bnode "head",rdfFirst,.iri a⟩ ∨
    t = ⟨.bnode "head",rdfRest,.bnode "middle"⟩ ∨
    t = ⟨.bnode "middle",rdfFirst,.iri b⟩ ∨
    t = ⟨.bnode "middle",rdfRest,.bnode "last"⟩ ∨
    t = ⟨.bnode "last",rdfFirst,.iri c⟩ ∨
    t = ⟨.bnode "last",rdfRest,.iri rdfNil⟩ ∨
    t = ⟨.iri a,rdfType,.iri owlThing⟩ ∨
    t = ⟨.iri b,rdfType,.iri owlThing⟩ ∨
    t = ⟨.iri c,rdfType,.iri owlThing⟩ ∨
    t = ⟨.iri a,q,.iri a⟩⟩

/-- Tables 8.1 and 8.3 provide the added cells and their class.
No distinct names or unique choice of the new class is required. -/
theorem with_enumeration (h : SemanticTables i p)
    (header : icext i ont (i.iIri VocabularyTables.owlOntology))
    (r : OnRange i (i.iIri q) [i.iIri a,i.iIri b])
    (inv : icext i (i.iIri q) (i.iIri owlInverseFunctionalProperty))
    (sequences : Sequences i) (enums : Enumerations i) (c : WfIri) :
    GraphDen.Satisfies i (extendedDomain q a b c) := by
  obtain ⟨s,read⟩ := sequences [i.iIri a,i.iIri b,i.iIri c]
  obtain ⟨d,enum⟩ := enums _ _ read
  have cls := OneOfLaws.enumeration h.boolean read enum
  have dom := r.domain h inv cls (by
    intro y hy
    simp at hy ⊢
    exact hy.imp_right Or.inl)
  simp only [SeqIs] at read
  obtain ⟨u,first,rest,v,second,next,_,third,last,rfl⟩ := read
  let assignment : BnodeAssignment i.idom := fun n =>
    if n = "ontology" then ont else if n = "class" then d else
    if n = "head" then s else if n = "middle" then u else v
  refine ⟨assignment,?_⟩
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl)
  · exact header
  · exact r.symmetric h.properties inv
  · exact dom
  · exact (h.vocabulary.classes.cls.2 _).mpr cls.typed
  · exact enum
  · exact first
  · exact rest
  · exact second
  · exact next
  · exact third
  · exact last
  · exact h.vocabulary.classes.thing.2 _
  · exact h.vocabulary.classes.thing.2 _
  · exact h.vocabulary.classes.thing.2 _
  · exact r.loops _ (List.mem_cons_self ..)

/-- The restriction asserting existence of a successor uses a single
blank node as the type and as the subject of all four class triples. -/
def withSuccessor (q a : WfIri) : GraphDen :=
  ⟨fun t =>
    t = ⟨.bnode "ontology",rdfType,.iri VocabularyTables.owlOntology⟩ ∨
    t = ⟨.iri q,rdfType,.iri owlTransitiveProperty⟩ ∨
    t = ⟨.iri a,rdfType,.bnode "restriction"⟩ ∨
    t = ⟨.bnode "restriction",rdfType,.iri owlRestriction⟩ ∨
    t = ⟨.bnode "restriction",rdfType,.iri owlClass⟩ ∨
    t = ⟨.bnode "restriction",owlOnProperty,.iri q⟩ ∨
    t = ⟨.bnode "restriction",owlSomeValuesFrom,.iri owlThing⟩⟩

/-- The property is transitive independently of comprehension.
Only the owl:someValuesFrom row of Table 8.4 supplies the restriction
used in the type assertion. -/
theorem with_some_values (h : SemanticTables i p)
    (header : icext i ont (i.iIri VocabularyTables.owlOntology))
    (r : OnRange i (i.iIri q) [i.iIri a,i.iIri b])
    (sym : icext i (i.iIri q) (i.iIri owlSymmetricProperty))
    (row : SomeValuesRow i) :
    GraphDen.Satisfies i (withSuccessor q a) := by
  obtain ⟨z,restr,mem,someEdge,onProp⟩ :=
    some_instance_of_row h row r.typed (r.loops (i.iIri a) (List.mem_cons_self ..))
  let assignment : BnodeAssignment i.idom := fun n => if n = "ontology" then ont else z
  refine ⟨assignment,?_⟩
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact header
  · exact r.transitive h.properties sym
  · exact mem
  · exact restr
  · exact (h.vocabulary.classes.cls.2 _).mpr (h.vocabulary.classes.restriction.2 _ restr)
  · exact onProp
  · exact someEdge

/-- The original stronger assumption has no Definition 4.2 model.
The preceding result isolates the single row used for this graph. -/
theorem with_restriction (h : SemanticTables i p)
    (header : icext i ont (i.iIri VocabularyTables.owlOntology))
    (r : OnRange i (i.iIri q) [i.iIri a,i.iIri b])
    (sym : icext i (i.iIri q) (i.iIri owlSymmetricProperty))
    {truth : i.idom} (extra : Restrictions i p.numbers truth) :
    GraphDen.Satisfies i (withSuccessor q a) :=
  with_some_values h header r sym extra.someValues

#print axioms with_enumeration
#print axioms with_some_values
#print axioms with_restriction
end L4Factoidal.OWL.RdfBased.NominalWitnesses
