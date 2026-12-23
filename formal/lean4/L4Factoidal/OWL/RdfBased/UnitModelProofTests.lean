/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4 and 5.6.
Full statement sets for the three catalogue pairs exercised through
RDF/XML in UnitModelCheckTests. Here the kernel checks the candidates
on triples. No parser correctness assumption enters the proofs.
-/
import L4Factoidal.OWL.RdfBased.UnitModel

namespace L4Factoidal.OWL.RdfBased.UnitModelCheck.ProofTests
open L4Factoidal.RDF Spec2004 RL VocabularyTables

private def ontology : Triple := ⟨.bnode "b0",rdfType,.iri owlOntology⟩
private def classType (c : WfIri) : Triple := ⟨.iri c,rdfType,.iri owlClass⟩
private def roleType (p : WfIri) : Triple := ⟨.iri p,rdfType,.iri owlObjectProperty⟩

private def restriction (p pred : WfIri) (node : BNodeId) : List Triple :=
  [⟨.bnode node,rdfType,.iri owlRestriction⟩,
   ⟨.bnode node,owlOnProperty,.iri p⟩,
   ⟨.bnode node,pred,.literal ⟨⟨"1",xsdNonNegativeInteger,none,none⟩,rfl⟩⟩]

private def subclass (c p pred : WfIri) (node : BNodeId) : List Triple :=
  ⟨.iri c,rdfsSubClassOf,.bnode node⟩ :: restriction p pred node

private def c2 : WfIri := ⟨"http://www.w3.org/2002/03owlt/cardinality/conclusions002#c",rfl⟩
private def p2 : WfIri := ⟨"http://www.w3.org/2002/03owlt/cardinality/conclusions002#p",rfl⟩

private def bounds :=
  [ontology,classType c2] ++ subclass c2 p2 owlMaxCardinality "b1" ++
    subclass c2 p2 owlMinCardinality "b2" ++ [roleType p2]

private def exactCount :=
  [ontology,classType c2] ++ subclass c2 p2 owlCardinality "b1" ++ [roleType p2]

private def c6 : WfIri := ⟨"http://www.w3.org/2002/03owlt/cardinality/conclusions006#c",rfl⟩
private def p6 : WfIri := ⟨"http://www.w3.org/2002/03owlt/cardinality/conclusions006#p",rfl⟩

private def intersection (rest : Term) : List Triple :=
  [⟨.iri c6,owlIntersectionOf,.bnode "b1"⟩,
   ⟨.bnode "b1",rdfFirst,.bnode "b0"⟩,
   ⟨.bnode "b1",rdfRest,rest⟩]

private def binary :=
  intersection (.bnode "b3") ++ restriction p6 owlMaxCardinality "b0" ++
    [⟨.bnode "b3",rdfFirst,.bnode "b2"⟩,⟨.bnode "b3",rdfRest,.iri rdfNil⟩] ++
    restriction p6 owlMinCardinality "b2"

private def singleton := intersection (.iri rdfNil) ++ restriction p6 owlCardinality "b0"

private def a : WfIri := ⟨"http://www.w3.org/2002/03owlt/equivalentClass/premises005#c1",rfl⟩
private def b : WfIri := ⟨"http://www.w3.org/2002/03owlt/equivalentClass/premises005#c2",rfl⟩
private def p : WfIri := ⟨"http://www.w3.org/2002/03owlt/equivalentClass/premises005#p",rfl⟩

private def subclasses :=
  [ontology,classType a] ++ subclass a p owlCardinality "b1" ++
    [classType b] ++ subclass b p owlCardinality "b2" ++ [roleType p]

private def equivalent : List Triple :=
  [ontology,classType a,⟨.iri a,owlEquivalentClass,.iri b⟩,classType b]

private def Readings (xs ys : List Triple) (claim : Graph2004 → Graph2004 → Prop) : Prop :=
  (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
  (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
  ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
  ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys → claim g h

private def Refuted (o : JointDatatypes.Options) (r : Reading) (multiple : Bool)
    (g h : Graph2004) : Prop :=
  let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
  g.Valid D.syntaxRules ∧ h.Valid D.syntaxRules ∧
  Rdf2004.Consistent D multiple (· = g) ∧ ¬ Rdf2004.Entails D multiple (· = g) (· = h)

/-- WebOnt-cardinality-002 and -006. A pair of bounds in the premise
need not supply an exact cardinality statement in the conclusion. -/
theorem bounds_without_exact {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    Readings bounds exactCount (Refuted o r multiple) ∧
    Readings binary singleton (Refuted o r multiple) :=
  ⟨counter_sound pair r multiple (xs := bounds) (ys := exactCount) (by decide +kernel),
   counter_sound pair r multiple (xs := binary) (ys := singleton) (by decide +kernel)⟩

/-- WebOnt-equivalentClass-005. Both graphs are consistent. The two
subclasses of an exact restriction need not be equivalent. -/
theorem subclasses_separated {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    Readings subclasses equivalent fun g h =>
      let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      Rdf2004.ValidReading D multiple .negative (· = g) (· = h) :=
  nonconclusion_sound pair r multiple (xs := subclasses) (ys := equivalent) (by decide +kernel)

#print axioms bounds_without_exact
#print axioms subclasses_separated
end L4Factoidal.OWL.RdfBased.UnitModelCheck.ProofTests
