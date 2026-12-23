/-
Checks for a model assigning fresh IRIs to the denotation of a
projected string. These are small graphs constructed directly in
Lean. Their RDF/XML counterparts are the responsibility of replay.
-/
import L4Factoidal.OWL.RdfBased.LiteralAliasCheck

namespace L4Factoidal.OWL.RdfBased.LiteralAliasCheck.Tests
open L4Factoidal.RDF Spec2004 RL VocabularyTables

private def x : WfIri := ⟨"urn:ex:x",rfl⟩
private def y : WfIri := ⟨"urn:ex:y",rfl⟩
private def p : WfIri := ⟨"urn:ex:p",rfl⟩
private def datum (u : WfIri) (s : String) : Triple := ⟨.iri u,p,.literal (Literal.string s)⟩
private def thing (u : WfIri) : Triple := ⟨.iri u,rdfType,.iri owlThing⟩
private def inverse : Triple := ⟨.iri p,rdfType,.iri owlInverseFunctionalProperty⟩
private def obj : Triple := ⟨.iri p,rdfType,.iri owlObjectProperty⟩
private def eq : Triple := ⟨.iri x,owlSameAs,.iri y⟩
private def both := [thing x,datum x "123",thing y,datum y "123"]
private def premise := inverse :: obj :: both
private def goal := [thing y,eq,thing x]

#guard check premise
#guard paired premise goal
#guard paired (premise.reverse ++ premise) (goal ++ goal.reverse)
#guard !paired (obj :: both) goal
#guard !paired premise (datum x "123" :: goal)
#guard !check (datum x "124" :: premise)
#guard !check (datum p "123" :: premise)
#guard !check (datum owlNothing "123" :: premise)
#guard !check [datum x "\x00"]
#guard !check [⟨.iri x,owlBottomObjectProperty,.literal (Literal.string "abc")⟩]
#guard !check (⟨.iri x,owlDifferentFrom,.iri y⟩ :: premise)
#guard !check (⟨.iri p,rdfType,.iri owlDatatypeProperty⟩ :: premise)

private def data (s : String) := [thing x,datum x s]
private def annotated (s : String) : List Triple :=
  ⟨.bnode "ontology",rdfType,.iri owlOntology⟩ ::
  ⟨.iri p,rdfType,.iri owlAnnotationProperty⟩ :: data s

#guard counter (data "foo") (data "bar")
#guard counter (annotated "foo") (annotated "bar")
#guard counter ((annotated "foo").reverse ++ annotated "foo") (annotated "bar").reverse
#guard !counter (data "foo") (data "foo")
#guard !counter (data "foo") (data "\x00")
#guard !counter (data "foo") (datum x "quux" :: data "bar")
#guard !counter (data "foo") [datum p "bar"]
#guard !counter (data "foo") []

-- The internal name is ordinary input in each of these positions.
#guard check [datum LiteralAlias.auxiliary "123"]
#guard check [⟨.iri x,LiteralAlias.auxiliary,.literal (Literal.string "123")⟩]
#guard !check [⟨.iri LiteralAlias.auxiliary,LiteralAlias.auxiliary,.literal (Literal.string "123")⟩]

-- A sibling of the OWL namespace may be assigned freely.
private def sibling : WfIri := ⟨"http://www.w3.org/2002/03owlt/example#p",rfl⟩
private def siblingData (s : String) : List Triple :=
  [⟨.iri x,sibling,.literal (Literal.string s)⟩]
#guard counter (siblingData "foo") (siblingData "bar")

variable {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool)
include pair

/-- Positive test.
Says: all preimages of these graphs give a valid positive test.
Does not say: the XML parsing stage has been verified. -/
theorem positive {g h : Graph2004} {pg : g.Projectable} {ph : h.Projectable}
    (src : g.project pg = .ofList premise) (dst : h.project ph = .ofList goal) :
    Rdf2004.ValidReading (JointDatatypes.rdf o AliasJoint.admitted
      (fun t => AliasProjection.language t = true) r) multiple .positive (· = g) (· = h) :=
  (paired_sound pair r multiple (xs := premise) (ys := goal) (by decide +kernel)).2.2
    g pg src h ph dst

/-- Negative test.
Says: the two annotation graphs have models separately and the
changed string is not entailed at these same parameters.
Does not say: all changes of literal spelling preserve inequality. -/
theorem negative {g h : Graph2004} {pg : g.Projectable} {ph : h.Projectable}
    (src : g.project pg = .ofList (annotated "foo"))
    (dst : h.project ph = .ofList (annotated "bar")) :
    Rdf2004.ValidReading (JointDatatypes.rdf o AliasJoint.admitted
      (fun t => AliasProjection.language t = true) r) multiple .negative (· = g) (· = h) :=
  (counter_sound pair r multiple (xs := annotated "foo") (ys := annotated "bar")
    (by decide +kernel)).2.2 g pg src h ph dst

#print axioms positive
#print axioms negative
end L4Factoidal.OWL.RdfBased.LiteralAliasCheck.Tests
