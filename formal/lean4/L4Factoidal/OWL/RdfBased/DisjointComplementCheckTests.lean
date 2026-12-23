import L4Factoidal.OWL.RdfBased.DisjointComplement

/-! The raw RDF graphs of the Approved positive DisjointClasses-001
in third_party/testing/owl/all.rdf. This checks the two presented
graphs independently of the RDF/XML parser and of Direct Semantics. -/
namespace L4Factoidal.OWL.RdfBased.DisjointComplementCheck.Tests
open L4Factoidal.RDF Spec2004 RL
open SharedRestrictionCheck (graph2004)

def boy : WfIri := ⟨"http://example.org/Boy",rfl⟩
def girl : WfIri := ⟨"http://example.org/Girl",rfl⟩
def stewie : WfIri := ⟨"http://example.org/Stewie",rfl⟩

def header : Triple := ⟨.bnode "ontology",rdfType,.iri VocabularyTables.owlOntology⟩
def declared (c : WfIri) : Triple := ⟨.iri c,rdfType,.iri owlClass⟩
def premise : List Triple :=
  [header,declared boy,declared girl,⟨.iri boy,owlDisjointWith,.iri girl⟩,
   ⟨.iri stewie,rdfType,.iri boy⟩]
def conclusion : List Triple :=
  [header,declared girl,⟨.iri stewie,rdfType,.bnode "c"⟩,⟨.bnode "c",rdfType,.iri owlClass⟩,
   ⟨.bnode "c",owlComplementOf,.iri girl⟩]

def sourceGraph := graph2004 premise (by decide)
def targetGraph := graph2004 conclusion (by decide)

#guard check premise conclusion
#guard check premise [⟨.iri girl,owlComplementOf,.bnode "other"⟩]
#guard check premise [⟨.bnode "other",owlComplementOf,.iri boy⟩]
#guard check premise [⟨.iri boy,owlComplementOf,.bnode "other"⟩]
#guard check (premise.reverse ++ premise) (conclusion ++ conclusion.reverse)
#guard !check premise [⟨.bnode "c",owlComplementOf,.iri owlThing⟩]
#guard !check premise [⟨.bnode "c",owlDisjointWith,.iri girl⟩]
#guard !check premise [⟨.bnode "c",owlComplementOf,.iri stewie⟩]
#guard !check premise [⟨.bnode "c",owlComplementOf,.bnode "other"⟩]
#guard !check premise [⟨.iri girl,owlComplementOf,.literal (Literal.string "c")⟩]
#guard !check premise [⟨.iri girl,owlComplementOf,.iri ⟨"urn:bad name",rfl⟩⟩]
#guard !check (⟨.iri stewie,rdfType,.iri girl⟩ :: premise) conclusion

-- Even identical blank labels in the premise and conclusion are
-- independent. Neither endpoint below fixes a class in the goal.
private def anonymous : List Triple := [⟨.bnode "x",owlDisjointWith,.bnode "y"⟩]
#guard DisjointModelCheck.check anonymous
#guard !check anonymous [⟨.bnode "x",owlComplementOf,.bnode "y"⟩]

theorem checked : check premise conclusion = true := by decide +kernel

theorem invariant (xs ys : List Triple) :
    check (xs ++ xs.reverse) (ys.reverse ++ ys) = check xs ys :=
  check_congr (fun _ => by simp) (fun _ => by simp)

/-- Disagreement with the positive expectation under the current
formalisation of §§4–5 applied to the unmodified RDF graphs. -/
theorem disagreement {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Reading) (multiple : Bool) :
    ¬ Rdf2004.Entails (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = sourceGraph) (· = targetGraph) :=
  nonentailment pair tag r multiple (source checked) (target checked) checked

#print axioms checked
#print axioms invariant
#print axioms disagreement
end L4Factoidal.OWL.RdfBased.DisjointComplementCheck.Tests
