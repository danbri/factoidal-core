/-
WebOnt-cardinality-001, -003 and WebOnt-equivalentClass-005.
Exercise the model search on the premises and on mutations of the proposed bounds.
The implication from a successful search to a semantic result is
proved in ExactModel. Close the three catalogue shapes in the kernel
and use guards for additional execution controls.
-/
import L4Factoidal.OWL.RdfBased.ExactModel

namespace L4Factoidal.OWL.RdfBased.ExactModelCheck.Tests
open L4Factoidal.RDF Spec2004 RL VocabularyTables

private def c : WfIri := ⟨"http://www.w3.org/2002/03owlt/cardinality/premises001#c",rfl⟩
private def p : WfIri := ⟨"http://www.w3.org/2002/03owlt/cardinality/premises001#p",rfl⟩
private def c3 : WfIri := ⟨"http://www.w3.org/2002/03owlt/cardinality/premises003#c",rfl⟩
private def p3 : WfIri := ⟨"http://www.w3.org/2002/03owlt/cardinality/premises003#p",rfl⟩
private def number (s : String) : Term := .literal ⟨⟨s,xsdNonNegativeInteger,none,none⟩,rfl⟩
private def bound (predicate : WfIri) (s : String) : Triple := ⟨.bnode "r",predicate,number s⟩

private def source (c p : WfIri) (s : String) : List Triple :=
  [⟨.bnode "o",rdfType,.iri owlOntology⟩,
   ⟨.iri c,rdfType,.iri owlClass⟩,
   ⟨.iri c,rdfsSubClassOf,.bnode "r"⟩,
   ⟨.bnode "r",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "r",owlOnProperty,.iri p⟩,
   bound owlCardinality s,
   ⟨.iri p,rdfType,.iri owlObjectProperty⟩]

private def target (c p : WfIri) (s : String) : List Triple :=
  [⟨.bnode "o",rdfType,.iri owlOntology⟩,
   ⟨.iri c,rdfType,.iri owlClass⟩,
   ⟨.iri c,rdfsSubClassOf,.bnode "r"⟩,
   ⟨.bnode "r",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "r",owlOnProperty,.iri p⟩,
   bound owlMaxCardinality s,
   ⟨.iri c,rdfsSubClassOf,.bnode "s"⟩,
   ⟨.bnode "s",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "s",owlOnProperty,.iri p⟩,
   ⟨.bnode "s",owlMinCardinality,number s⟩,
   ⟨.iri p,rdfType,.iri owlObjectProperty⟩]

private def premise := source c p
private def bounds := target c p

private def Refuted (o : JointDatatypes.Options) (r : Reading) (multiple : Bool)
    (xs ys : List Triple) : Prop :=
  (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
  (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
  ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
  ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
    let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
    g.Valid D.syntaxRules ∧ h.Valid D.syntaxRules ∧
    Rdf2004.Consistent D multiple (· = g) ∧
      ¬ Rdf2004.Entails D multiple (· = g) (· = h)

theorem both {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    Refuted o r multiple (source c p "1") (target c p "1") ∧
    Refuted o r multiple (source c3 p3 "2") (target c3 p3 "2") := by
  constructor
  · exact counter_sound xml r multiple (xs := source c p "1") (ys := target c p "1") (by decide +kernel)
  · exact counter_sound xml r multiple (xs := source c3 p3 "2") (ys := target c3 p3 "2") (by decide +kernel)

#print axioms both

private def firstClass : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/equivalentClass/premises005#c1",rfl⟩
private def otherClass : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/equivalentClass/premises005#c2",rfl⟩
private def shared : WfIri :=
  ⟨"http://www.w3.org/2002/03owlt/equivalentClass/premises005#p",rfl⟩

private def subclasses : List Triple :=
  source firstClass shared "1" ++
   [⟨.iri otherClass,rdfType,.iri owlClass⟩,
    ⟨.iri otherClass,rdfsSubClassOf,.bnode "s"⟩,
    ⟨.bnode "s",rdfType,.iri owlRestriction⟩,
    ⟨.bnode "s",owlOnProperty,.iri shared⟩,
    ⟨.bnode "s",owlCardinality,number "1"⟩]

/-- Both subclass extensions can be empty. This only discharges
the consistency task of WebOnt-equivalentClass-005. -/
theorem subclasses_consistent {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList subclasses) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList subclasses →
      let D := JointDatatypes.rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      g.Valid D.syntaxRules ∧ Rdf2004.Consistent D multiple (· = g) :=
  sound xml r multiple (xs := subclasses) (by decide +kernel)

#print axioms subclasses_consistent

#guard !counter subclasses
  [⟨.bnode "o",rdfType,.iri owlOntology⟩,
   ⟨.iri firstClass,rdfType,.iri owlClass⟩,
   ⟨.iri firstClass,owlEquivalentClass,.iri otherClass⟩,
   ⟨.iri otherClass,rdfType,.iri owlClass⟩]

#guard check (premise "1")
#guard check (premise "2")
#guard check (premise "0")
#guard check (premise "123456789123456789123456789")
#guard check (premise "1" ++ premise "2")
#guard counter (premise "1") (bounds "1")
#guard counter ((premise "2").reverse ++ premise "2") ((bounds "2").reverse ++ bounds "2")
#guard counter (premise "0") [bound owlMinCardinality "0"]
#guard counter (premise "1") [bound owlMaxCardinality "1"]
#guard !counter (premise "2") (premise "2")
#guard !counter (premise "1") []
#guard !counter (premise "1") [bound owlQualifiedCardinality "1"]
#guard !check (premise "-1")
#guard !check (premise "1.0")
#guard !check (bound owlMaxCardinality "2" :: premise "2")
#guard !check (bound owlQualifiedCardinality "1" :: premise "1")
#guard !check (⟨.bnode "r",owlCardinality,.literal (Literal.string "1")⟩ :: premise "1")
#guard !check (⟨.iri p,rdfType,.iri owlClass⟩ :: premise "1")
#guard !check (⟨.iri c,rdfType,.bnode "r"⟩ :: premise "1")

end L4Factoidal.OWL.RdfBased.ExactModelCheck.Tests
