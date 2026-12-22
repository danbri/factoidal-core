import L4Factoidal.OWL.RdfBased.RestrictionModel

/-! Controls for assignments to the restriction witnesses.
A refusal means the proposed assignment has no certificate here. -/
namespace L4Factoidal.OWL.RdfBased.RestrictionModelCheck.Tests
open L4Factoidal.RDF RL
open VocabularyTables (owlTopObjectProperty owlOntology owlNamedIndividual)

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def a : WfIri := ⟨"urn:a",rfl⟩
private def b : WfIri := ⟨"urn:b",rfl⟩
private def x : WfIri := ⟨"urn:x",rfl⟩
private def y : WfIri := ⟨"urn:y",rfl⟩
private def edge (s pred o : WfIri) : Triple := ⟨.iri s,pred,.iri o⟩
private def on : Triple := ⟨.bnode "r",owlOnProperty,.iri p⟩
private def instanceOf : Triple := ⟨.iri x,rdfType,.bnode "r"⟩
private def declared := [⟨.bnode "r",rdfType,.iri owlRestriction⟩,
  edge p rdfType owlObjectProperty,edge a rdfType owlClass]
private def someEdge : Triple := ⟨.bnode "r",owlSomeValuesFrom,.iri a⟩
private def allEdge : Triple := ⟨.bnode "r",owlAllValuesFrom,.iri a⟩
private def value : Triple := ⟨.bnode "r",owlHasValue,.iri y⟩
private def source := [instanceOf,on,allEdge,edge x p y]

-- The onProperty object determines the predicate's alias even
-- if the application or property declaration is encountered first.
#guard check facts
#guard check source
#guard check (source.reverse ++ source)
#guard check (declared ++ [someEdge,edge x p y,on])
#guard check (declared ++ [instanceOf,on,value])
#guard check [value,on,edge x p y]
#guard check [on,instanceOf,⟨.bnode "r",owlSomeValuesFrom,.iri owlThing⟩]
#guard check [on,someEdge,⟨.iri a,owlEquivalentClass,.bnode "r"⟩,edge x rdfType a]
#guard check [on,allEdge,⟨.iri owlThing,rdfsSubClassOf,.bnode "r"⟩]
#guard check [on,edge p rdfType owlNamedIndividual,edge a rdfType owlNamedIndividual,
  edge p rdfType owlOntology,⟨.bnode "r",rdfType,.iri owlOntology⟩]

-- Both roles in a property comparison must have a compatible alias.
private def compare (filler : WfIri) := [on,⟨.bnode "r",filler,.iri a⟩,
  edge b owlOnProperty q,edge b filler a,edge p rdfsSubPropertyOf q]
#guard check (compare owlAllValuesFrom)
#guard check (compare owlSomeValuesFrom)
#guard check (compare owlHasValue)
#guard check [on,someEdge,edge y owlOnProperty p,edge y owlSomeValuesFrom b,
  edge a rdfsSubClassOf b]
#guard !check [on,edge p rdfsSubPropertyOf q]
#guard !check [on,edge p rdfType owlClass]
#guard !check [on,edge p rdfType owlFunctionalProperty]
#guard !check [on,edge p owlOnProperty q]

-- Blank nodes have the same role discipline but their own scope.
private def blank : Triple := ⟨.bnode "r",owlOnProperty,.bnode "urn:p"⟩
#guard check [blank,⟨.bnode "urn:p",rdfType,.iri owlObjectProperty⟩,edge p rdfType owlClass]
#guard !check [blank,⟨.bnode "urn:p",rdfType,.iri owlClass⟩]
#guard !check [blank,edge x p y]
#guard check [edge x owlOnProperty owlTopObjectProperty,edge x owlTopObjectProperty y]
#guard !check [edge x owlOnProperty owlThing]

-- Syntax, vocabulary and resource guards apply before model transfer.
#guard !check []
#guard !check declared
#guard !check [on,⟨.iri ⟨"urn:with space",rfl⟩,rdfType,.iri owlClass⟩]
#guard !check [on,⟨.bnode "r",owlHasValue,.literal (Literal.string "value")⟩]
#guard !check [on,⟨.bnode "r",owlHasValue,.tripleTerm (.iri x) p (.iri y)⟩]
#guard !check [on,edge rdfFirst p y]
#guard !check [on,edge x rdfFirst y]
#guard !check [on,edge x p rdfFirst]

theorem same_graph (xs : List Triple) :
    plan (xs.reverse ++ xs) = plan xs ∧ check (xs.reverse ++ xs) = check xs :=
  ⟨plan_congr (fun _ => by simp),check_congr (fun _ => by simp)⟩

/-- The model facts are an explicit hypothesis, including the
restriction and the actual edge for the same role. -/
theorem assignment {i : RDF.Interp}
    (sound : GraphDen.HoldsAll i (AliasSearch.blanks i (plan source)) (.ofList facts)) :
    GraphDen.HoldsAll (Rename.rename i (plan source).change)
      (AliasSearch.blanks i (plan source)) (.ofList source) :=
  holds sound (by decide +kernel)

/-- A model of the original graph at either RDF reading and either
tuple setting, in addition to the reduction to ground facts. -/
theorem inhabited {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool) :
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = SharedRestrictionCheck.graph2004 source (by decide +kernel)) :=
  consistent pair tag r multiple _ (by decide +kernel)

#print axioms inhabited
#print axioms same_graph
#print axioms assignment
end L4Factoidal.OWL.RdfBased.RestrictionModelCheck.Tests
