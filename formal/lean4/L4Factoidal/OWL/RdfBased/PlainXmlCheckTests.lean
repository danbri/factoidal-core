/-
The RDF/XML shapes of WebOnt-FunctionalProperty-002,
WebOnt-InverseFunctionalProperty-002 and WebOnt-sameAs-001. Use
fresh names here. EqualityPropagationTests covers the native RDF
2004 terms of the catalogue pairs.
-/
import L4Factoidal.OWL.RdfBased.PlainXmlCheck

namespace L4Factoidal.OWL.RdfBased.PlainXmlCheck.Tests
open L4Factoidal.RDF Spec2004 PlainXmlInput
open L4Factoidal.Syntax.RdfXml (parseRdfXmlWith)

private def base := "http://example.org/input"

private def doc (body : String) :=
  r##"<r:RDF xmlns:r="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
    xmlns:o="http://www.w3.org/2002/07/owl#" xmlns:e="http://example.org/input#">"## ++
    body ++ "</r:RDF>"

private def assertion (attr : String) :=
  "<e:q" ++ attr ++ ">value</e:q>"

private def src (attr := "") := doc (
  r##"<o:FunctionalProperty r:ID="p"/>
    <r:Description r:ID="s">
      <e:p><r:Description r:ID="x">"## ++ assertion attr ++
  r##"</r:Description></e:p>
      <e:p r:resource="#y"/>
    </r:Description>"##)

private def dst (attr := "") := doc (
  r##"<r:Description r:about="#y">"## ++ assertion attr ++ "</r:Description>")

private def inverse := doc r##"<o:InverseFunctionalProperty r:ID="p"/>
  <r:Description r:ID="x"><e:p r:resource="#s"/><e:q>value</e:q></r:Description>
  <r:Description r:ID="y"><e:p r:resource="#s"/></r:Description>"##

private def same := doc r##"<o:Ontology/><o:Class r:ID="x">
  <o:sameAs><o:Class r:ID="y"/></o:sameAs>
  <e:q>value</e:q></o:Class><o:AnnotationProperty r:ID="q"/>"##

private def target := doc r##"<o:Ontology/><o:Class r:about="#y">
  <e:q>value</e:q></o:Class><o:AnnotationProperty r:about="#q"/>"##

private def parses (p c : String) (test : List Triple → List Triple → Bool) : Bool :=
  match parseRdfXmlWith .rdf2004 p (some base), parseRdfXmlWith .rdf2004 c (some base) with
  | .ok xs, .ok ys => test xs ys
  | _, _ => false

private def positive (p c : String) := parses p c (check base p c)

#guard positive (src "") (dst "")
#guard positive inverse (dst "")
#guard positive same target
#guard parses (src "") (dst "") fun xs ys =>
  check base (src "") (dst "") (xs.reverse ++ xs) (ys.reverse ++ ys)
#guard parses (src "") (dst "") fun _ ys =>
  decode ys == [⟨.iri ⟨"http://example.org/input#y",rfl⟩,
    ⟨"http://example.org/input#q",rfl⟩,.plain ⟨"value",none⟩⟩]

-- The existing parser collapses these spellings to the same terms.
-- The restricted adapter must decline even when the attribute is
-- nested or uses another RDF namespace prefix.
private def typed := r##" r:datatype="http://www.w3.org/2001/XMLSchema#string""##
private def aliasAttr := r##" xmlns:a="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
  a:datatype="http://www.w3.org/2001/XMLSchema#str&#105;ng""##

#guard parses (src "") (src typed) fun xs ys => xs == ys
#guard parses (dst "") (dst aliasAttr) fun xs ys => xs == ys
#guard !positive (src typed) (dst "")
#guard !positive (src "") (dst aliasAttr)
#guard !positive (src typed) (dst typed)
#guard !positive (src " xml:lang='en'") (dst " xml:lang='en'")

-- Inputs must agree with the given documents in both directions.
#guard parses (src "") (dst "") fun xs ys =>
  !check base (src "") (dst "") (xs ++ ys) ys
#guard parses (src "") (dst "") fun xs ys =>
  !check base (src "") (dst "") xs.tail ys
#guard parses (src "") (dst "") fun xs ys =>
  !check "http://example.org/other" (src "") (dst "") xs ys
#guard parses (src "") (dst "") fun xs ys =>
  !check base (src "") "<" xs ys
#guard !positive (src "") ((dst "").replace "value" "another")
#guard !positive ((src "").replace "FunctionalProperty" "ObjectProperty") (dst "")

theorem presentation (p c : String) (xs ys : List Triple) :
    check base p c (xs.reverse ++ xs) (ys ++ ys) = check base p c xs ys :=
  check_congr (by simp) (by simp)

#print axioms presentation
end L4Factoidal.OWL.RdfBased.PlainXmlCheck.Tests
