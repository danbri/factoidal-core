/-
Mixed keys in OWL 2 RDF-Based Semantics, Table 5.14.
Transcription of the RDF/XML graphs of rdfbased-sem-key-def,
http://owl.semanticweb.org/id/Rdfbased-2Dsem-2Dkey-2Ddef .
The catalogue replay checks the parser separately.
-/
import L4Factoidal.OWL.RdfBased.KeyListModel

namespace L4Factoidal.OWL.RdfBased.KeyListCheck.Tests
open L4Factoidal.RDF Spec2004 RL

private def x : Subject := .iri ⟨"http://www.example.org#x",rfl⟩
private def y : Subject := .iri ⟨"http://www.example.org#y",rfl⟩
private def z : Term := .iri ⟨"http://www.example.org#z",rfl⟩
private def c : WfIri := ⟨"http://www.example.org#c",rfl⟩
private def p : WfIri := ⟨"http://www.example.org#p1",rfl⟩
private def q : WfIri := ⟨"http://www.example.org#p2",rfl⟩

private def key : List Triple :=
  [⟨.iri c,owlHasKey,.bnode "head"⟩,⟨.bnode "head",rdfFirst,.iri p⟩,
   ⟨.bnode "head",rdfRest,.bnode "tail"⟩,⟨.bnode "tail",rdfFirst,.iri q⟩,
   ⟨.bnode "tail",rdfRest,.iri rdfNil⟩]

private def values (a : Subject) (s : String) : List Triple :=
  [⟨a,rdfType,.iri c⟩,⟨a,p,z⟩,⟨a,q,.literal (Literal.string s)⟩]

private def premise := values x "data" ++ values y "data" ++ key
private def conclusion : List Triple := [⟨x,owlSameAs,y.toTerm⟩]

#guard check premise
#guard check (premise.reverse ++ premise)
#guard check (key ++ values (.bnode "x") "data")
#guard check (⟨.bnode "head",rdfType,.iri RDFS.rdfList⟩ :: premise)
#guard SharedValueCheck.consequence premise conclusion

-- Changing a value can defeat equality inference while the
-- consistency witness still works.
private def different := values x "data" ++ values y "Data" ++ key
#guard check different
#guard !SharedValueCheck.consequence different conclusion

-- The check sees additional links, preserves protected predicates,
-- and uses the same denotation for each occurrence of an IRI.
#guard !check key
#guard !check (values x "data")
#guard !check (⟨x,owlDifferentFrom,y.toTerm⟩ :: premise)
#guard !check (⟨.bnode "tail",rdfRest,.bnode "head"⟩ :: premise)
#guard !check (⟨.bnode "head",rdfFirst,.iri owlBottomObjectProperty⟩ :: premise)
#guard !check (⟨x,owlBottomDataProperty,.literal (Literal.string "data")⟩ :: premise)
#guard !check (⟨x,c,.literal (Literal.string "data")⟩ :: premise)
#guard !check (⟨.iri q,rdfType,.iri owlFunctionalProperty⟩ :: premise)
#guard !check (key ++ values x "\x00")
#guard !check (⟨x,p,.tripleTerm x p z⟩ :: premise)

/-- Example of a non-vacuous consequence.
Says: every pair of RDF 2004 readings of these two graphs has a
consistent premise and the equality follows in all models.
Does not say: every XML parser recovers these statements. -/
theorem result {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool)
    {g h : Graph2004} {pg : g.Projectable} {ph : h.Projectable}
    (eg : g.project pg = .ofList premise) (eh : h.project ph = .ofList conclusion) :
    let D := JointDatatypes.rdf o AliasJoint.admitted
      (fun t => AliasProjection.language t = true) r
    Rdf2004.ValidReading D multiple .positive (· = g) (· = h) := by
  have checks : check premise = true ∧ SharedValueCheck.consequence premise conclusion = true :=
    by decide +kernel
  exact (paired xml r multiple checks.1 checks.2).2.2 g pg eg h ph eh

#print axioms result
end L4Factoidal.OWL.RdfBased.KeyListCheck.Tests
