/-
RDF Concepts (2004) §5.1, OWL 2 Structural Specification §4.8.
https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/#XMLLiteral-lexical-space
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#XML_Literals

Canonical XML 1.0 §2.3, element, namespace and attribute nodes.
https://www.w3.org/TR/2001/REC-xml-c14n-20010315#ProcessingModel
Exclusive XML Canonicalization 1.0 §3 changes namespace selection
and inheritance. It retains the element start-tag delimiters.
https://www.w3.org/TR/2002/REC-xml-exc-c14n-20020718/

A necessary condition on the external canonical XML predicate, with
comments and an empty InclusiveNamespaces PrefixList. No XML reader or
canonicaliser is assumed correct.
-/
import L4Factoidal.OWL.DirectXmlLiteral

namespace L4Factoidal.OWL.DS.XmlLiteral

/-- A weak consequence of XML 1.0 §2.3 NameChar and the QName grammar.
It excludes all XML whitespace, slash and the tag terminator. Neither
ASCII-only names nor full name validation are assumed.
https://www.w3.org/TR/2000/REC-xml-20001006#NT-NameChar -/
def NameUnit (c : Char) : Prop := 0x20 < c.toNat ∧ c ≠ '/' ∧ c ≠ '>'

instance (c : Char) : Decidable (NameUnit c) := by unfold NameUnit; infer_instance

/-- A start tag is written with an explicit closing angle bracket
even for an empty element. If namespace or attribute nodes are
rendered, the first one starts with one U+0020 followed by its name.
The rest of the output, including any quoted value, is unconstrained. -/
def AfterName (cs : List Char) : Prop :=
  (∃ rest, cs = '>' :: rest) ∨ (∃ c rest, NameUnit c ∧ cs = ' ' :: c :: rest)

/-- If the *first* two characters look like element markup, account
for the initial name and the following delimiter. Literal less-than
signs in character data are escaped. No condition is made on the
interior of a comment or processing instruction, on end tags, or on
fragments starting with text, including leading whitespace. -/
def InitialMarkup (text : String) : Prop :=
  ∀ c cs, text.toList = '<' :: c :: cs →
    c = '!' ∨ c = '?' ∨ c = '/' ∨
      (NameUnit c ∧ ∃ name tail, (∀ u ∈ name, NameUnit u) ∧
        AfterName tail ∧ cs = name ++ tail)

/-- A necessary output constraint for the externally supplied syntax.
Satisfying this constraint alone cannot establish canonicality. -/
def CanonicalStart (s : Syntax) : Prop :=
  ∀ text, s.exclusiveWithComments text → InitialMarkup text

theorem CanonicalStart.lexical {s : Syntax} (law : CanonicalStart s)
    {text : String} (h : s.lexical text) : InitialMarkup text :=
  law text h.2.1

#print axioms CanonicalStart.lexical
end L4Factoidal.OWL.DS.XmlLiteral
