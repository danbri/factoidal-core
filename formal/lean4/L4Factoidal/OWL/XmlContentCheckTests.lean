/-
The kernel certificates use explicit forests. The additional guards
exercise the untrusted XML reader. Both paths use the original XML
lexical forms, including leading and trailing whitespace.
-/
import L4Factoidal.OWL.XmlContentCheck
import L4Factoidal.OWL.JointLiteralScopeTests
import L4Factoidal.OWL.XmlCanonicalCheck

namespace L4Factoidal.OWL.XmlContentCheck.Tests
open DS.XmlLiteral DS.XmlLiteral.Content
open JointLiteralScope.Tests (diagram first203 second203 first204 second204 xmlFS)

def xhtml := "http://www.w3.org/1999/xhtml"

private def illustration (tail : Expanded) : Expanded :=
  .element "br" xhtml [] .empty (.text "\n" (.element "img" xhtml
    [⟨"alt","Venn diagram"⟩, ⟨"longdesc","vn.html"⟩, ⟨"src","vn.png"⟩, ⟨"title","Venn"⟩]
    .empty tail))

private def message (word : String) : Expanded :=
  .element "span" xhtml [⟨"xml:lang","en"⟩] (.text "\n        "
    (.element "b" xhtml [] (.text word .empty) .empty)) .empty

private theorem lexical {s : String} (e : Expanded) (h : verify e s = true) :
    fragment.lexical s := (exists_iff s).mp ⟨e,h⟩

set_option maxHeartbeats 2400000 in
theorem valid202 : fragment.lexical diagram :=
  lexical (illustration .empty) (by decide +kernel)

set_option maxHeartbeats 2400000 in
theorem valid203 : fragment.lexical first203 ∧ fragment.lexical second203 :=
  ⟨lexical (.text "\n" (illustration (.text "\n\n" .empty))) (by decide +kernel),
   lexical (illustration (.text "\n" .empty)) (by decide +kernel)⟩

set_option maxHeartbeats 2400000 in
theorem valid204 : fragment.lexical first204 ∧ fragment.lexical second204 :=
  ⟨lexical (message "Good!") (by decide +kernel),lexical (message "Bad!") (by decide +kernel)⟩

theorem no_line_break : ¬ fragment.lexical "<a\nx=\"b\"></a>" :=
  XmlCanonicalCheck.not_lexical canonical_start (by decide +kernel)

#guard check diagram
#guard check first203
#guard check second203
#guard check first204
#guard check second204
#guard !check xmlFS
#guard check ""
#guard check "\nα β 🌍\t"
#guard check "<b xmlns=\"https://example.org/x\">α</b>"
#guard check "<a xmlns=\"http://a.example/x\"><b></b></a>"
#guard check "<a xmlns=\"http://a.example/x\"><b xmlns=\"http://b.example/\"></b><b></b></a>"
#guard check "<a xmlns=\"http://a.example/x\" z=\"q\" xml:lang=\"en\"></a>"
#guard !check "<a xmlns=\"http://a.example/x\" xml:lang=\"en\" z=\"q\"></a>"
#guard !check "<a xmlns=\"http://a.example/x\"><b xmlns=\"http://a.example/x\"></b></a>"
#guard !check "<a xmlns=\"http://a.example/x\" z=\"q\" a=\"b\"></a>"
#guard !check "<a xmlns=\"http://a.example/x\" a=\"q\" a=\"q\"></a>"
#guard !check "<a xmlns=\"http://a.example/x\"/>"
#guard !check "<a xmlns='http://a.example/x'></a>"
#guard !check "<a xmlns=\"relative\"></a>"
#guard !check "<a xmlns=\"http://www.w3.org/XML/1998/namespace\"></a>"
#guard !check "<a xmlns=\"http://www.w3.org/2000/xmlns/\"></a>"
#guard !check "<a xmlns=\"http://a.example/x\"></b>"
#guard !check "a\r\nb"
#guard !check "a</host><host>b"
-- Outside the fragment. Failure alone never denotes ill-typedness.
#guard !check "<!--hello-->"
#guard !check "<a></a>"
#guard !check "a&amp;b"
#guard !check "<p:a xmlns:p=\"http://example.org/x\"></p:a>"
#guard !verify (.text "a]]>b" .empty) "a]]>b"
#guard !verify (.text "\u0000" .empty) "\u0000"
#guard !verify (.element "a:b" xhtml [] .empty .empty) "<a:b xmlns=\"http://www.w3.org/1999/xhtml\"></a:b>"

#print axioms valid202
#print axioms valid203
#print axioms valid204
#print axioms no_line_break
end L4Factoidal.OWL.XmlContentCheck.Tests
