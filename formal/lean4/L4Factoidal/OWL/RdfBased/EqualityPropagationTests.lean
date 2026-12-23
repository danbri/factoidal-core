/-
Native RDF 2004 transcriptions of three positive WebOnt tests in
third_party/testing/owl/all.rdf. Relative references use each XML
document's base. The untagged strings have no rdf:datatype attribute.
The blank ontology nodes can use the same label since each graph
has its own existential assignment. This tests the graphs directly,
independently of the RDF/XML parser and its shared projection.
-/
import L4Factoidal.OWL.RdfBased.EqualityPropagationCheck
import L4Factoidal.OWL.RdfBased.PlainVocabulary

namespace L4Factoidal.OWL.RdfBased.EqualityPropagationCheck.Tests
open L4Factoidal.RDF Spec2004 RL
open VocabularyTables (owlOntology)

private def prop2 : WfIri := ⟨"http://www.example.org/prop2",rfl⟩
private def value : Object := .plain ⟨"value",none⟩

variable {o : JointDatatypes.Options}

/-- Two statements about the same projected input. The original RDF
2004 graphs meet all positive-test requirements, while another
consistent premise graph with the very same projection does not
entail this conclusion. -/
structure Readings (o : JointDatatypes.Options) (r : Reading) (multiple : Bool)
    (xs ys : List Statement) (pg : (graph xs).Projectable) : Prop where
  valid : Rdf2004.ValidReading
    (JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r)
    multiple .positive (· = graph xs) (· = graph ys)
  alternative : ∃ (u : Graph2004) (pu : u.Projectable),
    u.project pu = (graph xs).project pg ∧
    let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
    Rdf2004.Consistent D multiple (· = u) ∧ ¬ Rdf2004.Entails D multiple (· = u) (· = graph ys)

private theorem readings (xml : Model.Expanded.XmlPair o) (r : Reading) (multiple : Bool)
    {xs ys : List Statement} (pg : (graph xs).Projectable) (ok : check xs ys = true)
    (s : String) (present : (graph ys).vocabulary.plain ⟨s,none⟩)
    (plan : AliasSearch.Plan)
    (input : AliasProjection.compatible (presentation xs pg) = true)
    (read : ProjectedLiterals.check (presentation xs pg) = true)
    (verify : AliasData.verify plan (presentation xs pg) = true) :
    Readings o r multiple xs ys pg := by
  have all := models xml r multiple pg plan input read verify
  exact ⟨Rdf2004.valid_positive_iff.mpr ⟨(sound ok).entails _ _,all _ pg rfl⟩,
    PlainVocabulary.projection_limit pg present all⟩

-- The model can interpret a functional or inverse-functional property
-- as identity and a fresh data predicate as the full relation to LV.
-- The verifier retains all protected names and checks every occurrence.
private def assignment (q data : WfIri) : AliasSearch.Plan where
  names u := if u = q then owlSameAs else
    if u = data then VocabularyTables.owlTopDataProperty else owlThing
  blanks _ := owlThing

-- WebOnt-FunctionalProperty-002
namespace Functional
private def name (s : String) : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/FunctionalProperty/premises002#" ++ s,
    by simp [isIri,String.isEmpty]⟩

def premise : List Statement :=
  [⟨.iri (name "prop"),rdfType,.iri owlFunctionalProperty⟩,
   ⟨.iri (name "subject"),name "prop",.iri (name "object1")⟩,
   ⟨.iri (name "object1"),prop2,value⟩,
   ⟨.iri (name "subject"),name "prop",.iri (name "object2")⟩]

def conclusion : List Statement := [⟨.iri (name "object2"),prop2,value⟩]

#guard check (premise.reverse ++ premise) (conclusion ++ conclusion)
#guard !check premise.tail conclusion
#guard !check premise [⟨.iri (name "object2"),prop2,.plain ⟨"value",some "en"⟩⟩]
-- The same projection does not permit changing RDF 2004 syntax.
#guard !check premise [⟨.iri (name "object2"),prop2,.typed ⟨"value",xsdString⟩⟩]

private theorem pg : (graph premise).Projectable := by
  intro t ht
  simp only [graph,premise,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> trivial

theorem scope (xml : Model.Expanded.XmlPair o) (r : Reading) (multiple : Bool) :
    Readings o r multiple premise conclusion pg := by
  exact readings xml r multiple pg (by decide +kernel) "value"
    ⟨⟨.iri (name "object2"),prop2,value⟩,by simp [graph,conclusion],rfl⟩
    (assignment (name "prop") prop2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Functional

-- WebOnt-InverseFunctionalProperty-002
namespace Inverse
private def name (s : String) : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/InverseFunctionalProperty/premises002#" ++ s,
    by simp [isIri,String.isEmpty]⟩

def premise : List Statement :=
  [⟨.iri (name "prop"),rdfType,.iri owlInverseFunctionalProperty⟩,
   ⟨.iri (name "subject1"),name "prop",.iri (name "object")⟩,
   ⟨.iri (name "subject1"),prop2,value⟩,
   ⟨.iri (name "subject2"),name "prop",.iri (name "object")⟩]

def conclusion : List Statement := [⟨.iri (name "subject2"),prop2,value⟩]

#guard !check (premise.take 3 ++ [⟨.iri (name "subject2"),name "prop",.iri (name "other")⟩])
  conclusion
#guard !check premise [⟨.iri (name "subject2"),name "other",value⟩]

private theorem pg : (graph premise).Projectable := by
  intro t ht
  simp only [graph,premise,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> trivial

theorem scope (xml : Model.Expanded.XmlPair o) (r : Reading) (multiple : Bool) :
    Readings o r multiple premise conclusion pg := by
  exact readings xml r multiple pg (by decide +kernel) "value"
    ⟨⟨.iri (name "subject2"),prop2,value⟩,by simp [graph,conclusion],rfl⟩
    (assignment (name "prop") prop2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Inverse

-- WebOnt-sameAs-001
namespace Same
private def name (s : String) : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/sameAs/premises001#" ++ s,
    by simp [isIri,String.isEmpty]⟩

private def description : Object := .plain ⟨"description of c1",none⟩

def premise : List Statement :=
  [⟨.bnode "ontology",rdfType,.iri owlOntology⟩,
   ⟨.iri (name "c1"),rdfType,.iri owlClass⟩,
   ⟨.iri (name "c1"),owlSameAs,.iri (name "c2")⟩,
   ⟨.iri (name "c2"),rdfType,.iri owlClass⟩,
   ⟨.iri (name "c1"),name "annotate",description⟩,
   ⟨.iri (name "annotate"),rdfType,.iri owlAnnotationProperty⟩]

def conclusion : List Statement :=
  [⟨.bnode "ontology",rdfType,.iri owlOntology⟩,
   ⟨.iri (name "c2"),rdfType,.iri owlClass⟩,
   ⟨.iri (name "c2"),name "annotate",description⟩,
   ⟨.iri (name "annotate"),rdfType,.iri owlAnnotationProperty⟩]

#guard !check (premise.filter fun t => t.p != owlSameAs) conclusion
#guard !check premise (⟨.iri (name "c3"),name "annotate",description⟩ :: conclusion)

private theorem pg : (graph premise).Projectable := by
  intro t ht
  simp only [graph,premise,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem scope (xml : Model.Expanded.XmlPair o) (r : Reading) (multiple : Bool) :
    Readings o r multiple premise conclusion pg := by
  exact readings xml r multiple pg (by decide +kernel) "description of c1"
    ⟨⟨.iri (name "c2"),name "annotate",description⟩,by simp [graph,conclusion],rfl⟩
    (assignment owlSameAs (name "annotate")) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Same

#print axioms Functional.scope
#print axioms Inverse.scope
#print axioms Same.scope
end L4Factoidal.OWL.RdfBased.EqualityPropagationCheck.Tests
