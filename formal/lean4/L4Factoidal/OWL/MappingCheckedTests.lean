/-
End-to-end controls for the finite reverse mapping, OWL 2 Mapping to RDF
Graphs, second edition, §§3.2.1–3.2.5. Failure means no result from this
reader. It is not a proof of nonexistence in the mapping relation.
-/
import L4Factoidal.OWL.MappingChecked

namespace L4Factoidal.OWL.Mapping.Checked.Tests
open L4Factoidal.RDF Struct Struct.Structural

private def ont : WfIri := ⟨"urn:ont", rfl⟩
private def c : WfIri := ⟨"urn:C", rfl⟩
private def d : WfIri := ⟨"urn:D", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def x : WfIri := ⟨"urn:x", rfl⟩
private def y : WfIri := ⟨"urn:y", rfl⟩
private def header := typeTriple (.iri ont) owlOntology
private def declC := typeTriple (.iri c) owlClass
private def declD := typeTriple (.iri d) owlClass
private def fact := typeTriple (.iri x) c
private def int (s : String) : WfLiteral := ⟨⟨s, xsdInteger, none, none⟩, rfl⟩
private def cell (b : BNodeId) (v next : Term) : List Triple :=
  [⟨.bnode b, rdfFirst, v⟩, ⟨.bnode b, rdfRest, next⟩]

-- In each example the axiom tests are disjoint. Check each expected
-- axiom exactly once, without prescribing an order for the output set.
private def accepts (xs : List Triple) (expected : List (Axiom → Bool)) : Bool :=
  [xs, xs.reverse, xs.reverse ++ xs].all fun ts =>
    match read ts with
    | none => false
    | some o =>
      o.iri == some ont && o.versionIri.isNone && o.imports.isEmpty && o.annotations.isEmpty &&
      o.axioms.length == expected.length && expected.all fun test => o.axioms.countP test == 1

private def rejects (xs : List Triple) : Bool :=
  [xs, xs.reverse, xs.reverse ++ xs].all fun ts => (read ts).isNone

private def declares (kind : EntityKind) (name : WfIri) : Axiom → Bool
  | .declaration [] k i => k == kind && i == name
  | _ => false

-- Encounter the subclass axiom before its intersection, whose list
-- refers to a restriction needing both an inverse and a complement.
private def nested : List Triple :=
  [header, declC, declD, typeTriple (.iri p) owlObjectProperty,
   ⟨.iri c, rdfsSubClassOf, .bnode "both"⟩,
   typeTriple (.bnode "both") owlClass,
   ⟨.bnode "both", owlIntersectionOf, .bnode "first"⟩] ++
  cell "first" (.iri d) (.bnode "last") ++ cell "last" (.bnode "r") (.iri rdfNil) ++
  [typeTriple (.bnode "r") owlRestriction,
   ⟨.bnode "r", owlOnProperty, .bnode "inv"⟩,
   ⟨.bnode "r", owlMinQualifiedCardinality, .literal (int "+02")⟩,
   ⟨.bnode "r", owlOnClass, .bnode "neg"⟩,
   ⟨.bnode "inv", owlInverseOf, .iri p⟩,
   typeTriple (.bnode "neg") owlClass,
   ⟨.bnode "neg", owlComplementOf, .iri c⟩]

private def nestedAxiom : Axiom → Bool
  | .subClassOf [] (.cls a) (.intersection [.cls b,
      .minCard 2 (.inverse r) (some (.complement (.cls z)))]) =>
    a == c && b == d && r == p && z == c
  | _ => false

#guard accepts nested [declares .cls c, declares .cls d, declares .objectProperty p, nestedAxiom]

-- Equal numeric values need not be equal RDF literals. A second
-- cardinality triple remains even after matching one of them.
#guard rejects (⟨.bnode "r", owlMinQualifiedCardinality, .literal (int "2")⟩ :: nested)
#guard rejects (⟨.bnode "first", rdfFirst, .iri c⟩ :: nested)
#guard rejects (nested ++ [typeTriple (.bnode "other") owlClass,
  ⟨.bnode "other", owlUnionOf, .bnode "first"⟩, ⟨.iri d, rdfsSubClassOf, .bnode "other"⟩])

-- A datatype restriction supplies the range for a data quantifier.
private def lo : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#minInclusive", rfl⟩
private def constrained : List Triple :=
  [header, typeTriple (.iri p) owlDatatypeProperty,
   ⟨.iri x, rdfType, .bnode "r"⟩, typeTriple (.bnode "r") owlRestriction,
   ⟨.bnode "r", owlOnProperty, .iri p⟩, ⟨.bnode "r", owlSomeValuesFrom, .bnode "dr"⟩,
   typeTriple (.bnode "dr") rdfsDatatype, ⟨.bnode "dr", owlOnDatatype, .iri xsdInteger⟩,
   ⟨.bnode "dr", owlWithRestrictions, .bnode "only"⟩, ⟨.bnode "f", lo, .literal (int "5")⟩] ++
  cell "only" (.bnode "f") (.iri rdfNil)

private def dataAxiom : Axiom → Bool
  | .classAssertion [] (.dataSomeValuesFrom [q] (.restriction dt [(facet,v)])) (.named i) =>
    q == p && dt == xsdInteger && facet == lo && v == int "5" && i == x
  | _ => false

#guard accepts constrained [declares .dataProperty p, dataAxiom]
#guard rejects (⟨.bnode "f", lo, .literal (int "6")⟩ :: constrained)

-- An annotation on a direct carrier belongs only to the axiom.
-- A plain axiom is also available, exercising annotation priority.
private def note (b : BNodeId) : Triple := ⟨.bnode b, rdfsComment, .literal (Literal.string "note")⟩
private def direct : List Triple :=
  [header, declC, fact, typeTriple (.bnode "a") owlAllDifferent, note "a",
   ⟨.bnode "a", owlDistinctMembers, .bnode "u"⟩] ++
  cell "u" (.iri x) (.bnode "v") ++ cell "v" (.iri y) (.iri rdfNil)

private def distinctAxiom : Axiom → Bool
  | .differentIndividuals [.mk [] k (.lit l)] [.named i, .named j] =>
    k == rdfsComment && l == Literal.string "note" && i == x && j == y
  | _ => false

private def plainFact : Axiom → Bool
  | .classAssertion [] (.cls a) (.named i) => a == c && i == x
  | _ => false

#guard accepts direct [declares .cls c, plainFact, distinctAxiom]

-- A Table 17 frame decorates a named assertion. No additional bare
-- assertion or standalone annotation assertion may appear.
private def frameRows := frameList owlAxiom "a" fact
private def annotated := [header, declC, fact, note "a"] ++ frameRows
private def markedFact : Axiom → Bool
  | .classAssertion [.mk [] k (.lit l)] (.cls a) (.named i) =>
    k == rdfsComment && l == Literal.string "note" && a == c && i == x
  | _ => false

#guard accepts annotated [declares .cls c, markedFact]
#guard rejects ([header, declC, note "a"] ++ frameRows)
#guard rejects ([header, declC, fact, note "a"] ++ frameRows.drop 1)
#guard rejects (⟨.bnode "a", owlAnnotatedSource, .iri y⟩ :: annotated)

-- Table 18 consumes the list after Table 16 consumed the declaration.
private def legacy : List Triple :=
  [header, declC, ⟨.iri c, owlOneOf, .bnode "u"⟩] ++
  cell "u" (.iri x) (.bnode "v") ++ cell "v" (.iri y) (.iri rdfNil)

private def enumeration (name : WfIri) : Axiom → Bool
  | .equivalentClasses [] [.cls a, .oneOf [.named i, .named j]] =>
    a == name && i == x && j == y
  | _ => false

#guard accepts legacy [declares .cls c, enumeration c]
#guard rejects (legacy ++ [declD, ⟨.iri d, owlOneOf, .bnode "u"⟩])
#guard rejects (legacy ++ cell "orphan" (.iri x) (.iri rdfNil))
#guard rejects (legacy ++ frameList owlAxiom "a" ⟨.iri c, owlOneOf, .bnode "u"⟩)

-- Two lists with the same members may have independent cells.
-- Reusing just the tail still violates the global list condition.
private def secondList (endCell : BNodeId) : List Triple :=
  [declD, ⟨.iri d, owlOneOf, .bnode "w"⟩] ++ cell "w" (.iri x) (.bnode endCell) ++
  cell endCell (.iri y) (.iri rdfNil)

#guard accepts (legacy ++ secondList "z")
  [declares .cls c, declares .cls d, enumeration c, enumeration d]
#guard rejects (legacy ++ secondList "v")

-- Check the shortcut through Tables 4–10 and a named assertion by
-- kernel reduction. A repeated assertion contributes only once.
private def markedHeader := (⟨.iri ont, rdfsLabel, .iri y⟩ : Triple)
private def presentation := [header, markedHeader, fact, fact, declC]
private def doc : Ontology where
  iri := some ont
  annotations := [.mk [] rdfsLabel (.iri y)]
  axioms := [.classAssertion [] (.cls c) (.named x), .declaration [] .cls c,
    .annotationAssertion [] rdfsLabel (.named ont) (.iri y)]

theorem header_and_assertion (fetch : WfIri → Option GraphDen) :
    Maps fetch (.ofList presentation) (ofDeclarations []) (doc.denote axiomId annotationId) :=
  NamedCheck.read_sound (g := presentation) (o := doc) rfl fetch

#guard (read presentation).any fun o =>
  o.axioms.length == 3 && o.annotations.length == 1 && o.axioms.countP (fun a =>
    match a with
    | .classAssertion [] (.cls k) (.named i) => k == c && i == x
    | _ => false) == 1

theorem header_same_result :
    read presentation = read [fact, declC, markedHeader, header] := by
  apply read_congr
  apply GraphDen.ofList_eq_iff.mpr
  intro t
  simp [presentation, or_comm, or_left_comm]

-- A declaration from another document can license an assertion. A
-- standalone read cannot assume successful resolution of the import.
private def usesImport : List Triple :=
  [header,⟨.iri ont, owlImports, .iri d⟩,fact]

#guard (read usesImport).isNone
#guard (populate (.ofList usesImport) []).isNone
#guard (populate (.ofList usesImport) [(.cls,c)]).any fun o =>
  o.imports == [d] && match o.axioms with
  | [.classAssertion [] (.cls k) (.named j)] => k == c && j == x
  | _ => false
#guard (populate (.ofList usesImport) [(.cls,c),(.datatype,c)]).isNone

#print axioms header_same_result

#print axioms header_and_assertion

end L4Factoidal.OWL.Mapping.Checked.Tests
