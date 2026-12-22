/- Regression cases for the projected grammar and its XML client. -/
import L4Factoidal.RDF.XmlPropertyCheck

namespace L4Factoidal.RDF.XmlPropertyCheck.Tests
open XmlPropertySyntax

private def rdf := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"

private def root : XML.Node :=
  .element "r:RDF" [⟨"xmlns:r", rdf⟩, ⟨"xmlns", "http://example.org/"⟩]
    [.element "holder" []
      [.element "dp" [⟨"r:datatype", rdf ++ "xmlliteral"⟩]
        [.element "r:RDF" [] []]]]

theorem typedMarkup :
    ∃ r, projectRoot root = some r ∧ ∀ v, ¬ Admissible v (view r) :=
  soundRoot (by decide +kernel)

private def emptyTyped : Entry := ⟨[.datatype], []⟩

theorem emptyTyped2004 : ¬ Production .rec2004 emptyTyped.view :=
  Entry.sound (by decide +kernel)

theorem emptyTyped2014 : Production .rec2014 emptyTyped.view :=
  .empty (some .datatype) rfl (by intro a; simp [emptyTyped, Entry.view, eq_comm]) rfl

theorem twoNodes (v : Edition) :
    ¬ Admissible v (view [[⟨[], [.element, .text, .element]⟩]]) :=
  blocked_sound (by cases v <;> decide +kernel)

theorem collection (v : Edition) :
    Admissible v (view [[⟨[.parseType "Collection"], [.element, .text, .element]⟩]]) :=
  blocked_eq_false_iff.mp (by cases v <;> decide +kernel)

private def document (body : String) : String :=
  "<r:RDF xmlns:r='" ++ rdf ++ "' xmlns='urn:e:'><r:Description>" ++
    body ++ "</r:Description></r:RDF>"

/-- Controls must reach the projected grammar to count. -/
private def clear (body : String) : Bool :=
  (project (document body)).any fun r => !blocked .rec2004 r && !blocked .rec2014 r

-- The contents of a datatype IRI cannot change the production.
#guard rejects (document ("<p r:datatype='" ++ rdf ++ "xmlliteral'><r:RDF/></p>"))
#guard rejects (document ("<p r:datatype='" ++ rdf ++ "XMLLiteral'><r:RDF/></p>"))
#guard rejects (document "<a/><p r:datatype='urn:t'>prefix<q/>suffix</p>")
#guard clear "<p r:datatype='urn:t' r:ID='a'>&lt;r:RDF/&gt;</p>"
#guard clear "<p r:datatype='urn:t'><![CDATA[<r:RDF/>]]></p>"
#guard clear "<p r:datatype='urn:t'> <!-- comment --><?t info?> </p>"
#guard rejectsIn .rec2004 (document "<p r:datatype='urn:t'/>")
#guard (project (document "<p r:datatype='urn:t'/>")).any (fun r => !blocked .rec2014 r)

-- Only immediate properties are projected. Literal content is opaque.
#guard clear "<p r:parseType='Literal'><p r:datatype='urn:t'><r:RDF/></p></p>"
#guard clear "<p r:parseType='Other'><q/></p>"
#guard clear "<p r:parseType='Resource'><q>word</q></p>"
#guard clear "<p r:parseType='Collection'><r:Description/> <q/></p>"
#guard rejects (document "<p><r:Description/> <q/></p>")
#guard clear "<p><r:Description/></p><s><q/></s>"
#guard clear "<p/>"
#guard clear "<p> <r:Description/> </p><q r:resource='urn:a'/><s r:nodeID='n'/>"
#guard rejects (document "<p r:resource='urn:a'>text</p>")
#guard rejects (document "<p r:nodeID='n'><q/></p>")
#guard rejects (document "<p r:nodeID='n' r:datatype='urn:t'/>")
#guard rejects (document "<p r:datatype='urn:t' r:resource='urn:a'/>")
#guard rejects (document "<p r:parseType='Literal' r:datatype='urn:t'>text</p>")

-- Attribute event URIs, prefix scope and the historical unqualified names.
#guard rejects (document ("<p xmlns:x='" ++ rdf ++ "' x:datatype='urn:t'><q/></p>"))
#guard rejects (document ("<p xmlns:x='" ++ rdf ++ "data' x:type='urn:t'><q/></p>"))
#guard clear "<p xmlns:r='urn:e:' r:datatype='urn:t'><q/></p>"
#guard clear "<p datatype='urn:t'><q/></p>"
#guard rejects (document "<p parseType='Literal' r:datatype='urn:t'>text</p>")
#guard rejects (document "<p resource='urn:a'><q/></p>")

-- §6 removes XML-reserved names from the event stream. The local
-- name of a prefixed QName is irrelevant to this test.
#guard clear "<p r:resource='urn:a'><XmlThing/></p>"
#guard clear "<p r:nodeID='n'><xml:thing/></p>"
#guard rejects (document "<p r:nodeID='n'><r:xmlThing/></p>")
#guard clear ("<p xmlns:XmLless='" ++ rdf ++ "' XmLless:resource='urn:a'><q/></p>")
#guard (project (document "<xml:p r:nodeID='n'>x</xml:p>")).any (fun r => r.map List.length == [0])
#guard (project (document "<p r:datatype='urn:t'><xml:thing>x</xml:thing></p>")).any
  (fun r => r.map List.length == [0])
#guard (project ("<XmLr:RDF xmlns:XmLr='" ++ rdf ++ "'/>")).isNone

-- Out of scope and failed projections are never evidence for rejection.
#guard (project "<broken").isNone
#guard (project (document "<p missing:datatype='urn:t'><q/></p>")).isNone
#guard (project "<holder><p/></holder>").isNone
#guard !rejects ("<?xml version='1.1'?>" ++ document "<p r:datatype='urn:t'><q/></p>")

#print axioms typedMarkup
#print axioms emptyTyped2004
#print axioms emptyTyped2014
#print axioms twoNodes
#print axioms collection
end L4Factoidal.RDF.XmlPropertyCheck.Tests
