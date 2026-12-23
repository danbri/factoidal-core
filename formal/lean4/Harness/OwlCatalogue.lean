/-
Shared OWL 2 test catalogue reader. Fixture metadata and scoring belong
to the harness. Reading an XML record supplies no semantic evidence.
-/
import Harness.Common
import L4Factoidal.XML.Document
import L4Factoidal.XML.Parser
import L4Factoidal.Syntax.RdfXml
import L4Factoidal.OWL.Conformance

open L4Factoidal.XML L4Factoidal.RDF
namespace OwlProbe

/-! ## Catalog reading -/

/-- Local name of a possibly-prefixed element name (`test:TestCase` →
`TestCase`). The catalogs bind `test:` to one namespace throughout, so
the local name identifies the element without a namespace pass. -/
def localName (s : String) : String :=
  match s.splitOn ":" with
  | [_, l] => l
  | _      => s

/-- The fragment of a `test:` / `rdf:` resource IRI
(`…testOntology#PositiveEntailmentTest` → `PositiveEntailmentTest`). -/
def fragmentOf (iri : String) : String := Harness.lastAfter iri "#"

/-- Every element of the tree, in document order. -/
def elementsOfAux : Node → List (String × List Attribute × List Node)
  | .element tag attrs kids =>
      (tag, attrs, kids) :: (kids.attach.flatMap fun n => elementsOfAux n.val)
  | _ => []
termination_by n => sizeOf n
decreasing_by
  have := List.sizeOf_lt_of_mem n.property
  simp_wf
  omega

/-- Concatenated text content of a node's direct text children. -/
def directText (kids : List Node) : String :=
  String.join (kids.filterMap (fun n => match n with
    | .text t  => some t
    | .cdata t => some t
    | _        => none))

def attrValue (attrs : List Attribute) (name : String) : Option String :=
  (attrs.find? (fun a => a.name == name)).map (·.value)

/-- One `test:TestCase`, as read from the catalog. -/
structure Case where
  iri           : String := ""
  id            : String := ""
  /-- Fragments of the `rdf:type` resources. -/
  types         : List String := []
  /-- Fragments of `test:semantics` (DIRECT / RDF-BASED). -/
  semantics     : List String := []
  /-- Test IRIs, preserving the asserted direction of §3.2.4 links. -/
  alternatives  : List String := []
  /-- Fragments of `test:normativeSyntax`. -/
  normSyntax    : List String := []
  premise       : Option String := none
  conclusion    : Option String := none
  nonConclusion : Option String := none
  fsPremise     : Bool := false
  /-- The FUNCTIONAL-SYNTAX premise / conclusion text, when the case
      carries one. Recording only the Boolean made every such case
      `unsupported` even where the subset parser can read it. -/
  fsPremiseText : Option String := none
  fsConclusionText : Option String := none
  fsNonConclusionText : Option String := none
  /-- `test:importedOntology` wrapper-node IRIs. -/
  imports       : List String := []
  /-- Fragments of `test:species` (`DL` / `FULL`). A case annotated with
      both is within OWL 2 DL: every DL ontology is also a Full one. -/
  species       : List String := []
  /-- Fragments of `test:status` (`Approved`, `Proposed`, `Extracredit`,
      `Rejected`; OWL 2 Conformance 3.2.8). Read for REPORTING only: no
      verdict depends on it. -/
  status        : List String := []
  /-- Fragments of `test:profile` (`EL`, `QL`, `RL`; OWL 2 Conformance
      3.2.6). Read for REPORTING only: no verdict depends on it. -/
  profiles      : List String := []
  exclusions    : List (String × String) := []
  /-- `test:rdfXmlInputOntology` on the case itself: the document of a
      case that has no premise (`WebOnt-imports-004` and its siblings),
      the way an import wrapper node carries the imported document. -/
  inputOntology : Option String := none
  /-- OWL 2 XML Serialization documents (`test:owlXmlPremiseOntology`,
      `test:owlXmlConclusionOntology`, `test:owlXmlNonConclusionOntology`).
      The vendored catalogs carry none; the readers are exercised by
      `L4Factoidal/OWL/OwlXmlTests.lean`. -/
  owlXmlPremise       : Option String := none
  owlXmlConclusion    : Option String := none
  owlXmlNonConclusion : Option String := none
deriving Inhabited

/-- An import wrapper node: the ontology IRI the premise's `owl:imports`
names, and its RDF/XML text. -/
structure ImportDoc where
  wrapper : String
  ontIri  : String
  text    : Option String
deriving Inhabited

def readCase (attrs : List Attribute) (kids : List Node) : Case := Id.run do
  let mut c : Case := { iri := (attrValue attrs "rdf:about").getD "" }
  for n in kids do
    match n with
    | .element tag a k =>
      let res := (attrValue a "rdf:resource").getD ""
      match localName tag with
      | "type"                        => c := { c with types := c.types ++ [fragmentOf res] }
      | "identifier"                  => c := { c with id := directText k }
      | "semantics"                   => c := { c with semantics := c.semantics ++ [fragmentOf res] }
      | "alternativeSemanticsTest"    => c := { c with alternatives := res :: c.alternatives }
      | "normativeSyntax"             => c := { c with normSyntax := c.normSyntax ++ [fragmentOf res] }
      | "rdfXmlPremiseOntology"       => c := { c with premise := some (directText k) }
      | "rdfXmlConclusionOntology"    => c := { c with conclusion := some (directText k) }
      | "rdfXmlNonConclusionOntology" => c := { c with nonConclusion := some (directText k) }
      | "fsPremiseOntology"           =>
          c := { c with fsPremise := true, fsPremiseText := some (directText k) }
      | "fsConclusionOntology"        =>
          c := { c with fsConclusionText := some (directText k) }
      | "fsNonConclusionOntology"     =>
          c := { c with fsNonConclusionText := some (directText k) }
      | "importedOntology"            => c := { c with imports := c.imports ++ [res] }
      | "species"                     => c := { c with species := c.species ++ [fragmentOf res] }
      | "status"                      => c := { c with status := c.status ++ [fragmentOf res] }
      | "profile"                     => c := { c with profiles := c.profiles ++ [fragmentOf res] }
      | "rdfXmlInputOntology"         => c := { c with inputOntology := some (directText k) }
      | "owlXmlPremiseOntology"       => c := { c with owlXmlPremise := some (directText k) }
      | "owlXmlConclusionOntology"    => c := { c with owlXmlConclusion := some (directText k) }
      | "owlXmlNonConclusionOntology" => c := { c with owlXmlNonConclusion := some (directText k) }
      | _ => pure ()
    | _ => pure ()
  return c

def readImportDoc (attrs : List Attribute) (kids : List Node) : Option ImportDoc := Id.run do
  let some w := attrValue attrs "rdf:about" | return none
  let mut ont : Option String := none
  let mut text : Option String := none
  for n in kids do
    match n with
    | .element tag a k =>
      match localName tag with
      | "importedOntologyIRI"  => ont := attrValue a "rdf:resource"
      | "rdfXmlInputOntology"  => text := some (directText k)
      | _ => pure ()
    | _ => pure ()
  match ont with
  | some o => return some { wrapper := w, ontIri := o, text := text }
  | none   => return none

/-- The vendored RDF/XML catalogues encode explicit exclusions as
sibling owl:NegativePropertyAssertion elements. Their order relative to
the test individual is immaterial. Only the test vocabulary is read. -/
private def exclusion (tag : String) (kids : List Node) : Option (String × String × String) := do
  guard (localName tag == "NegativePropertyAssertion")
  let resource := fun (name : String) => kids.findSome? fun
    | .element t a _ => if localName t == name then attrValue a "rdf:resource" else none
    | _ => none
  let src ← resource "sourceIndividual"
  let key ← resource "assertionProperty"
  let obj ← resource "targetIndividual"
  let ns := "http://www.w3.org/2007/OWL/testOntology#"
  guard (key.startsWith ns && obj.startsWith ns)
  return (src, fragmentOf key, fragmentOf obj)

def Case.facet (c : Case) (key value : String) : L4Factoidal.OWL.Conformance.Annotation :=
  let stated := match key with
    | "profile" => c.profiles
    | "species" => c.species
    | "semantics" => c.semantics
    | _ => []
  L4Factoidal.OWL.Conformance.annotation (stated.contains value) (c.exclusions.contains (key, value))

#guard (Case.facet {} "profile" "RL") == .missing
#guard (Case.facet {exclusions := [("profile", "RL")]} "profile" "RL") == .negative
#guard (Case.facet {profiles := ["EL", "QL"]} "profile" "QL") == .positive
#guard (Case.facet {profiles := ["EL"], exclusions := [("profile", "EL")]}
  "profile" "EL") == .conflict

structure Catalog where
  cases   : List Case
  imports : List ImportDoc

/-- Read one catalog file. Returns `none` if the Lean XML parser could
not read it — which is itself a measurement, so the caller reports it
rather than hiding it. -/
def readCatalog (path : System.FilePath) : IO (Option Catalog) := do
  let src ← IO.FS.readFile path
  match parseXML src with
  | .error e =>
      IO.println s!"  XML PARSE FAILED for {path}: {repr e}"
      return none
  | .ok doc =>
      let els := elementsOfAux doc.root
      let negatives := els.filterMap (fun (tag, _, kids) => exclusion tag kids)
      let cases := els.filterMap fun (tag, attrs, kids) => do
        guard (localName tag == "TestCase")
        let c := readCase attrs kids
        let exclusions := negatives.filterMap fun (src, fact) =>
          if src == c.iri then some fact else none
        return { c with
          exclusions := exclusions.eraseDups, types := c.types.eraseDups,
          species := c.species.eraseDups, semantics := c.semantics.eraseDups,
          status := c.status.eraseDups, profiles := c.profiles.eraseDups,
          alternatives := c.alternatives.eraseDups,
          normSyntax := c.normSyntax.eraseDups, imports := c.imports.eraseDups}
      if cases.isEmpty then
        IO.eprintln s!"Empty catalogue {path}"
        return none
      if cases.any (fun c => c.iri.isEmpty || c.id.isEmpty) ||
          (cases.map (·.iri)).eraseDups.length != cases.length ||
          (cases.map (·.id)).eraseDups.length != cases.length then
        IO.eprintln s!"Missing or duplicate test identity in {path}"
        return none
      let imports := els.filterMap (fun (tag, attrs, kids) =>
        if localName tag == "TestCase" then none else readImportDoc attrs kids)
      return some { cases := cases, imports := imports }

/-- OWL 2 Structural Specification §4.8 refers to RDF 2004 §5.1.
Select the corresponding RDF/XML literal production explicitly. -/
def literalMode : L4Factoidal.Syntax.RdfXml.XmlLiteralMode := .rdf2004

def parseDoc (what : String) (base : String) (text : String) : Except String Graph :=
  match L4Factoidal.Syntax.RdfXml.parseRdfXmlWith literalMode text (some base) with
  | .ok g    => .ok g
  | .error e => .error s!"parser: {what}: {e.msg} (at {e.pos})"

/-- §3.2.8 gives status a functional property with four distinct values.
An absent assertion or a conflict cannot select the Approved subset.
An unknown spelling requires interpretation outside this export. -/
def statusOf (c : Case) : String :=
  match c.status.eraseDups with
  | [] => "other"
  | [s] => if ["Approved", "Proposed", "Rejected", "Extracredit"].contains s
           then s else "unrecognised"
  | _ => "conflict"

namespace Checked
open L4Factoidal.OWL.Conformance

def summary (name : String) (s : Score) : String :=
  s!"{name}: {s.correct} correct, {s.wrong} wrong, {s.unknown} unknown, {s.error} error (out of {s.total})"

end Checked
end OwlProbe
