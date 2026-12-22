/-
Exclusive XML Canonicalization 1.0 §3, with comments, empty
InclusiveNamespaces PrefixList. RDF/XML (2004) §7.2.17 uses this
variant for all the children of a property element.
https://www.w3.org/TR/2002/REC-xml-exc-c14n-20020718/
https://www.w3.org/TR/2004/REC-rdf-syntax-grammar-20040210/#parseTypeLiteralPropertyElt

The input is an XML tree with namespace bindings supplied by its
ancestors. This renderer assumes namespace-well-formed input with
absolute namespace names. It does not select arbitrary XPath subsets.
-/
import L4Factoidal.XML.Canonical

namespace L4Factoidal.XML.Exclusive
open Canonical

/-- An unprefixed attribute has no namespace. Only an unprefixed
element can visibly use the default binding. -/
def visible (tag : String) (attrs : List Attribute) (p : String) : Bool :=
  (splitQName tag).1 == p ||
    (p != "" && attrs.any fun a => !isNsDeclName a.name && (splitQName a.name).1 == p)

/-- A declaration may be inherited from the source document without
having been rendered. Compare with the closest binding in the output.
This includes undeclaration of a previously rendered default. -/
def declarations (rendered own : Scope) (tag : String) (attrs : List Attribute) : Scope :=
  (renderedDecls rendered own).filter fun b => visible tag attrs b.1

mutual

def node (inScope rendered : Scope) : Node → String
  | .text s | .cdata s => escText s
  | .comment s => "<!--" ++ s ++ "-->"
  | .pi t d => "<?" ++ t ++ (if d.isEmpty then "" else " " ++ d) ++ "?>"
  | .element tag attrs children =>
    let own := extendScope inScope (nsDecls attrs)
    let ds := declarations rendered own tag attrs
    let start := "<" ++ tag ++ declText ds ++ attrText own attrs ++ ">"
    nodesAcc own (extendScope rendered ds) children start ++ "</" ++ tag ++ ">"

def nodesAcc (inScope rendered : Scope) : List Node → String → String
  | [], acc => acc
  | n :: ns, acc => nodesAcc inScope rendered ns (acc ++ node inScope rendered n)

end

theorem nodesAcc_eq (sc out : Scope) (ns : List Node) (acc : String) :
    nodesAcc sc out ns acc = acc ++ String.join (ns.map (node sc out)) := by
  induction ns generalizing acc with
  | nil => simp [nodesAcc]
  | cons n ns ih => simp [nodesAcc,ih,String.append_assoc]

/-- Sibling roots each start with an empty output namespace context. -/
def content (inScope : Scope) (children : List Node) : String :=
  nodesAcc inScope rootScope children ""

theorem content_eq (sc : Scope) (ns : List Node) :
    content sc ns = String.join (ns.map (node sc rootScope)) := by
  simp [content,nodesAcc_eq]

#print axioms content_eq
end L4Factoidal.XML.Exclusive
