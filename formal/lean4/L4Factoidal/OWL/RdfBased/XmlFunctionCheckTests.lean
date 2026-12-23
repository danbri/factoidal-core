/-
Regression controls for the RDF-Based reading of the XML lexical
forms in WebOnt-miscellaneous-202, 203 and 204. Use the same terms
as the Direct Semantics tests. The declarations here are RDF edges.
-/
import L4Factoidal.OWL.JointLiteralScopeTests
import L4Factoidal.OWL.RdfBased.XmlFunctionCheck

namespace L4Factoidal.OWL.RdfBased.XmlFunctionCheck.Tests
open L4Factoidal.RDF Spec2004 RL
open JointLiteralScope.Tests (diagram first203 second203 first204 second204)

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def xmlTerm (s : String) : Term := .literal ⟨⟨s,rdfXMLLiteral,none,none⟩,rfl⟩
private def edge (s : String) : Triple := ⟨.bnode "x",p,xmlTerm s⟩
private def func : Triple := ⟨.iri p,rdfType,.iri owlFunctionalProperty⟩
private def data : Triple := ⟨.iri p,rdfType,.iri owlDatatypeProperty⟩
private def core (s t : String) := [func,data,edge s,edge t]

-- Different spellings of the source markup can yield the same
-- lexical form. Whitespace in the content survives canonicalisation.
#guard !clash (core diagram diagram)
#guard clash (core first203 second203)
#guard clash (core first204 second204)
#guard clash (core first203 second203).reverse
#guard clash (core first204 second204 ++ core first204 second204)
#guard clash (core "<b>text</b>" "<b>text<!--note--></b>")

-- Both declarations, a common subject, a common property and two
-- XML objects are required. An unrelated ambiguous string is harmless.
#guard !clash [data,edge first203,edge second203]
#guard !clash [func,edge first203,edge second203]
#guard !clash [func,data,edge first203,⟨.bnode "y",p,xmlTerm second203⟩]
#guard !clash [func,data,edge first203,⟨.bnode "x",q,xmlTerm second203⟩]
#guard !clash [func,data,edge first203,⟨.bnode "x",p,.literal (Literal.string second203)⟩]
#guard clash (⟨.bnode "x",q,.literal (Literal.string "other")⟩ :: core first203 second203)

variable {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    {g : Graph2004} {pg : g.Projectable}

theorem whitespace (proj : g.project pg = .ofList (core first203 second203)) :
    ¬ Rdf2004.Consistent D multiple (· = g) :=
  inconsistent D multiple (by decide +kernel) proj

theorem text (proj : g.project pg = .ofList (core first204 second204)) :
    ¬ Rdf2004.Consistent D multiple (· = g) :=
  inconsistent D multiple (by decide +kernel) proj

#print axioms whitespace
#print axioms text
end L4Factoidal.OWL.RdfBased.XmlFunctionCheck.Tests
