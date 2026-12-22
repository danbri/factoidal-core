/-
FS2RDF-literals-ar, normative Functional Syntax, typed rdf:XMLLiteral.
The reader's decoded lexical form starts with <rdf:RDF followed by
a line feed, before the first namespace declaration. Canonical XML
1.0 §2.3 requires one U+0020 at that position.
-/
import L4Factoidal.OWL.XmlCanonicalCheck
import L4Factoidal.OWL.JointLiteralScopeTests

namespace L4Factoidal.OWL.XmlCanonicalCheck.Tests
open L4Factoidal.RDF DS RdfBased.JointDatatypes
open JointLiteralScope.Tests (xmlFS diagram first203 second203 first204 second204)

def literalFS : WfLiteral := ⟨⟨xmlFS,rdfXMLLiteral,none,none⟩,rfl⟩

/-- This calculation is independent of all datatype parameters. -/
theorem bad_prefix : rejectText xmlFS = true := by decide +kernel

theorem not_canonical {s : XmlLiteral.Syntax} (law : XmlLiteral.CanonicalStart s) :
    ¬ s.exclusiveWithComments xmlFS :=
  fun ok => violates bad_prefix (law _ ok)

theorem not_in_lexical_space {s : XmlLiteral.Syntax} (law : XmlLiteral.CanonicalStart s) :
    ¬ s.lexical xmlFS :=
  not_lexical law bad_prefix

theorem not_in_scope (o : Options) (law : XmlLiteral.CanonicalStart o.xml) :
    ¬ (Struct.DL.allNames (direct o)).literals literalFS :=
  sound o law (Bool.and_eq_true_iff.mpr ⟨rfl,bad_prefix⟩)

#guard reject literalFS
#guard !reject (Literal.string xmlFS)
#guard rejectText "<a\nx=\"1\"></a>"
#guard rejectText "<a\tx=\"1\"></a>"
#guard rejectText "<a\rx=\"1\"></a>"
#guard rejectText "<a  x=\"1\"></a>"
#guard rejectText "<a \nx=\"1\"></a>"
#guard rejectText "<a ></a>"
#guard rejectText "<a/>"
#guard rejectText "<a />"

-- These examples are outside the rejection condition. No XML
-- well-formedness or full canonicality follows from this fact.
#guard !rejectText ""
#guard !rejectText "<a></a>"
#guard !rejectText "<élément></élément>"
#guard !rejectText "<n:a xmlns:n=\"urn:n\" n:x=\"/&gt;\"></n:a>"
#guard !rejectText "<a value=\"/>&#x9;&#xA;\"></a>"
#guard !rejectText "text\n&lt;tag/&gt;"
#guard !rejectText "<!-- <a/>\n<b/> -->"
#guard !rejectText "<?p <a/>\n<b/>?>"
#guard !rejectText "\n<a/>"
#guard !rejectText "<p><a/></p>"
#guard !rejectText "<a x=\"1\"/>"
#guard !rejectText diagram
#guard !rejectText first203
#guard !rejectText second203
#guard !rejectText first204
#guard !rejectText second204

#print axioms bad_prefix
#print axioms not_canonical
#print axioms not_in_lexical_space
#print axioms not_in_scope
end L4Factoidal.OWL.XmlCanonicalCheck.Tests
