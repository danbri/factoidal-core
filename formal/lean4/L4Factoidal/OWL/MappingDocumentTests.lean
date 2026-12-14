/-
Synthetic RDF graphs for the diagnostic OWL 2 Mapping client.
These controls test proposed documents and particular refusal paths.
A proposal still needs the remaining mapping and DL checks.
-/
import L4Factoidal.OWL.MappingDocument
import L4Factoidal.OWL.MappingBinaryAxioms

namespace L4Factoidal.OWL.Mapping.Document.Tests
open L4Factoidal.RDF Struct

private def a : WfIri := ⟨"urn:A", rfl⟩
private def b : WfIri := ⟨"urn:B", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def doc : WfIri := ⟨"urn:doc", rfl⟩
private def header := typeTriple (.iri doc) owlOntology
private def sub : Triple := ⟨.iri a, rdfsSubClassOf, .iri b⟩
private def classes := [typeTriple (.iri a) owlClass, typeTriple (.iri b) owlClass]
private def base := header :: classes
private def note (s : Subject) : Triple := ⟨s, rdfsComment, .iri q⟩
private def frame := frameList owlAxiom "u" sub
private def marked := note (.bnode "u") :: sub :: frame ++ base

private def accepts (xs : List Triple) (ok : Ontology → Bool) : Bool :=
  match read xs with
  | .ok o => ok o
  | .error _ => false

private def rejects (xs : List Triple) (reason : String) : Bool :=
  match read xs with
  | .ok _ => false
  | .error e => e == reason

private def orphan (xs : List Triple) : Bool := rejects xs "unresolved reification"

-- One decorated axiom, no additional bare copy. Duplicate triples
-- do not make a second main triple or a second frame.
private def decorated (o : Ontology) : Bool :=
  o.axioms.length == 3 && o.axioms.any fun
    | .subClassOf [.mk [] ap (.iri z)] (.cls c) (.cls d) =>
      ap == rdfsComment && z == q && c == a && d == b
    | _ => false

#guard accepts marked decorated
#guard accepts (marked.reverse ++ marked) decorated
#guard accepts (sub :: sub :: base ++ base) fun o =>
  o.axioms.length == 3 && o.axioms.any fun
    | .subClassOf [] (.cls c) (.cls d) => c == a && d == b
    | _ => false

-- Missing main, missing links, wrong target, competing frames, and
-- multiple targets or other arcs on one frame all fail coverage.
#guard orphan (frame ++ base)
#guard orphan (sub :: frame.tail ++ base)
#guard orphan (sub :: frame.dropLast ++ base)
#guard orphan (sub :: frameList owlAxiom "u" {sub with o := .iri a} ++ base)
#guard orphan (marked ++ frameList owlAxiom "v" sub)
#guard orphan (⟨.bnode "u", owlAnnotatedTarget, .iri a⟩ :: marked)
#guard orphan (⟨.bnode "u", owlSameAs, .iri a⟩ :: marked)
#guard orphan (⟨.iri p, owlAnnotatedProperty, .iri q⟩ :: base)
#guard orphan [header, typeTriple (.bnode "unused") owlAxiom]

-- Table 10 consumes this annotation before Table 17. Its owl:Axiom
-- frame is left unmatched. An owl:Annotation frame instead records
-- the child and preserves both the header and non-RIND projection.
private def label : Triple := ⟨.iri doc, rdfsLabel, .literal (Literal.string "sample")⟩
private def tagged (kind : WfIri) :=
  header :: label :: note (.bnode "n") :: frameList kind "n" label
private def nested (o : Ontology) : Bool :=
  match o.annotations, o.axioms with
  | [.mk [.mk [] c (.iri x)] l (.lit v)],
    [.annotationAssertion [.mk [] d (.iri y)] m (.named s) (.lit w)] =>
      o.iri == some doc && s == doc && c == rdfsComment && d == c && x == q && y == x &&
      l == rdfsLabel && m == l && v == Literal.string "sample" && w == v
  | _, _ => false

#guard orphan (tagged owlAxiom)
#guard accepts (tagged owlAnnotation) nested
#guard accepts ((tagged owlAnnotation).reverse ++ tagged owlAnnotation) nested
#guard accepts [header, label, label] fun o =>
  o.annotations.length == 1 && o.axioms.length == 1

-- Annotation property axioms survive Table 10. Table 17 can attach
-- an annotation to a subproperty axiom with two assigned AP names.
private def declP := typeTriple (.iri p) owlAnnotationProperty
private def declQ := typeTriple (.iri q) owlAnnotationProperty
private def subAP : Triple := ⟨.iri p, rdfsSubPropertyOf, .iri q⟩
private def apBase := [header, declP, declQ, subAP]
#guard accepts apBase fun o => o.axioms.any fun
  | .subAnnotationPropertyOf [] i j => i == p && j == q
  | _ => false
#guard accepts (note (.bnode "ap") :: frameList owlAxiom "ap" subAP ++ apBase) fun o =>
  o.axioms.length == 3 && o.axioms.any fun
    | .subAnnotationPropertyOf [.mk [] k (.iri z)] i j =>
      i == p && j == q && k == rdfsComment && z == q
    | _ => false
#guard rejects [header, declP, subAP] "unresolved annotation subproperty"
#guard rejects [header, declQ, subAP] "unresolved annotation subproperty"
#guard accepts [header, declP, ⟨.iri p, rdfsRange, .iri b⟩] fun o => o.axioms.any fun
  | .annotationPropertyRange [] i j => i == p && j == b
  | _ => false

-- A user-defined AP assertion has the same Table 10/17 interaction
-- as a built-in header annotation. The AP declaration itself remains
-- a Table 16 occurrence, eligible for an owl:Axiom frame.
private def raw : Triple := ⟨.iri a, p, .iri b⟩
#guard accepts [header, declP, raw, raw] fun o =>
  o.axioms.length == 2 && o.axioms.any fun
    | .annotationAssertion [] k (.named x) (.iri y) => k == p && x == a && y == b
    | _ => false
#guard orphan ([header, declP, raw, note (.bnode "u")] ++ frameList owlAxiom "u" raw)
#guard accepts ([header, declP, note (.bnode "u")] ++ frameList owlAxiom "u" declP) fun o =>
  match o.axioms with
  | [.declaration [.mk [] ap (.iri z)] .annotationProperty i] => ap == rdfsComment && z == q && i == p
  | _ => false

-- A direct carrier takes its own annotations. It cannot use an
-- additional owl:Axiom frame on the carrier's type triple.
private def carrier := typeTriple (.bnode "diff") owlAllDifferent
private def cell (name : BNodeId) (item : WfIri) (next : Term) : List Triple :=
  [⟨.bnode name, rdfFirst, .iri item⟩, ⟨.bnode name, rdfRest, next⟩]
private def members (owner first : BNodeId) : Triple := ⟨.bnode owner, owlMembers, .bnode first⟩
private def tailCell := cell "tail" b (.iri rdfNil)
private def diff := [header, carrier, note (.bnode "diff"), members "diff" "first"] ++
  cell "first" a (.bnode "tail") ++ tailCell
private def annotatedDifferent (o : Ontology) : Bool :=
  match o.axioms with
  | [.differentIndividuals [.mk [] ap (.iri z)] [.named i, .named j]] =>
      ap == rdfsComment && z == q && i == a && j == b
  | _ => false

#guard accepts diff annotatedDifferent
#guard accepts (diff ++ diff.reverse) annotatedDifferent
#guard orphan (frameList owlAxiom "ax" carrier ++ diff)
#guard rejects [header, typeTriple (.iri a) owlAllDifferent] "unsupported axiom carrier"

-- Sharing a head or a tail between two *different* list occurrences
-- is distinct from repeating an RDF triple.
private def second (first : BNodeId) :=
  [typeTriple (.bnode "another") owlAllDifferent, members "another" first]
private def badList (xs : List Triple) := rejects xs "malformed or shared RDF list"

#guard badList (diff ++ second "first")
#guard badList (diff ++ second "new" ++ cell "new" a (.bnode "tail"))
#guard badList (diff ++ [⟨.bnode "first", rdfFirst, .iri b⟩])
#guard badList (diff ++ [⟨.bnode "first", rdfRest, .iri rdfNil⟩])
#guard badList diff.dropLast
#guard badList [header, carrier, members "diff" "first", ⟨.bnode "first", rdfFirst, .iri a⟩,
  ⟨.bnode "first", rdfRest, .bnode "first"⟩]
#guard accepts (diff ++ second "new" ++ cell "new" b (.bnode "end") ++
    cell "end" a (.iri rdfNil)) fun o => o.axioms.length == 2

-- An invalid version never disappears into the proposal. A caller
-- with resolved imports may supply declarations without emitting
-- those declarations as local axioms.
private def imports : Triple := ⟨.iri doc, owlImports, .iri b⟩
private def version : Triple := ⟨.iri doc, owlVersionIRI, .iri a⟩
private def remote := [header, version, imports, imports, declP, subAP]
#guard rejects [header, ⟨.iri doc, owlVersionIRI, .literal (Literal.string "bad")⟩]
    "missing or ambiguous header"
#guard rejects [header, declP, typeTriple (.iri p) owlObjectProperty] "incompatible declarations"
#guard rejects remote "requires import or include resolution"
#guard match prepare remote [(.annotationProperty, q)] with
  | none => false
  | some prep =>
    match candidate prep [(.annotationProperty, q)] with
    | .error _ => false
    | .ok o =>
      o.iri == some doc && o.versionIri == some a && o.imports == [b] &&
      o.axioms.length == 2 &&
      o.axioms.any (fun | .declaration [] .annotationProperty i => i == p | _ => false) &&
      o.axioms.any (fun | .subAnnotationPropertyOf [] i j => i == p && j == q | _ => false)

-- An OWL 1 compatibility row can supply an equivalence at the end
-- of §3.2.5. It cannot provide a Table 16 main for a Table 17 frame.
private def legacy : Triple := ⟨.iri a, owlOneOf, .bnode "list"⟩
private def legacyGraph := legacy :: base ++ cell "list" b (.iri rdfNil)
#guard accepts legacyGraph fun o => o.axioms.any fun
  | .equivalentClasses [] [.cls i, .oneOf [.named j]] => i == a && j == b
  | _ => false
#guard orphan (frameList owlAxiom "u" legacy ++ legacyGraph)
#guard orphan (note (.bnode "u") :: legacyGraph ++ frameList owlAxiom "u" legacy)

-- Grouping outgoing arcs into a direct carrier must never discard
-- another triple. Both membership predicates at once are ambiguous.
#guard rejects (⟨.bnode "diff", owlSameAs, .iri p⟩ :: diff) "unmatched axiom carrier arcs"
#guard rejects (⟨.bnode "diff", owlDistinctMembers, .bnode "more"⟩ :: diff ++
  cell "more" a (.bnode "last") ++ cell "last" b (.iri rdfNil)) "unmatched axiom carrier arcs"

private def dp := typeTriple (.iri p) owlDatatypeProperty
private def dq := typeTriple (.iri q) owlDatatypeProperty
private def oq := typeTriple (.iri q) owlObjectProperty
private def subProp : Triple := ⟨.iri p, rdfsSubPropertyOf, .iri q⟩
private def unsupported (xs : List Triple) : Bool :=
  match read xs with
  | .ok _ => false
  | .error e => e.startsWith "unsupported Table 16 body"

-- Assignment of the subject as a data property cannot fill the
-- assignment slot of the object. A mixed or missing pair fails.
#guard unsupported [header, dp, subProp]
#guard unsupported [header, dp, oq, subProp]
#guard unsupported [header, dp, oq, {subProp with p := owlEquivalentProperty}]
#guard unsupported [header, dp, oq, {subProp with p := owlPropertyDisjointWith}]
#guard accepts [header, dp, dq, subProp] fun o => o.axioms.any fun
  | .subDataPropertyOf [] i j => i == p && j == q
  | _ => false

private def assertion := typeTriple (.iri a) b
#guard unsupported [header, assertion]
#guard accepts (assertion :: base) fun o => o.axioms.any fun
  | .classAssertion [] (.cls i) (.named j) => i == b && j == a
  | _ => false
#guard accepts [header, typeTriple (.iri a) owlThing] fun o => o.axioms.length == 1

-- Type markers with no matching restriction would otherwise vanish.
private def mark := typeTriple (.bnode "restriction") owlRestriction
private def onP : Triple := ⟨mark.s, owlOnProperty, .iri q⟩
private def someB : Triple := ⟨mark.s, owlSomeValuesFrom, .iri b⟩
private def someSub : Triple := ⟨.iri a, rdfsSubClassOf, mark.s.toTerm⟩
private def someGraph := mark :: onP :: someB :: someSub :: oq :: base

#guard rejects [header, mark] "unmatched restriction marker"
#guard rejects [header, oq, mark, onP] "unmatched restriction marker"
#guard rejects (⟨mark.s, owlAllValuesFrom, .iri b⟩ :: someGraph) "unmatched restriction marker"
#guard accepts (someGraph ++ someGraph.reverse) fun o => o.axioms.any fun
  | .subClassOf [] (.cls i) (.someValuesFrom (.prop k) (.cls j)) => i == a && k == q && j == b
  | _ => false

end L4Factoidal.OWL.Mapping.Document.Tests
