import L4Factoidal.OWL.MappingClassCheck

/-! Controls for the Boolean and enumeration rows of OWL 2 Mapping Tables 13 and 15. -/
namespace L4Factoidal.OWL.Mapping.Match.ClassCheckTests
open L4Factoidal.RDF Struct

private def c : WfIri := ⟨"urn:C", rfl⟩
private def i : WfIri := ⟨"urn:i", rfl⟩
private def j : WfIri := ⟨"urn:j", rfl⟩
private def a : Assignments where
  CE s := if s == .iri c then some (.cls c)
    else if s == .bnode "nested" then some (.complement (.cls c)) else none
  DR _ := none
  OPE _ := none
  DPE _ := none
  AP _ := none

private def root (p : WfIri) (h : Term) : List Triple :=
  [typeTriple (.bnode "x") owlClass, ⟨.bnode "x", p, h⟩]

private def cell (b : BNodeId) (y next : Term) : List Triple :=
  [⟨.bnode b, rdfFirst, y⟩, ⟨.bnode b, rdfRest, next⟩]

private def one (p : WfIri) (x : Term) :=
  root p (.bnode "u") ++ cell "u" x (.iri rdfNil)

private def two (p : WfIri) (x y : Term) :=
  root p (.bnode "u") ++ cell "u" x (.bnode "v") ++ cell "v" y (.iri rdfNil)

private def three (last : Term) :=
  root owlUnionOf (.bnode "u") ++ cell "u" (.iri c) (.bnode "v") ++
  cell "v" (.bnode "nested") (.bnode "w") ++ cell "w" last (.iri rdfNil)

-- Each positive control also checks equality of the proposed footprint
-- with the expected set in the presence of duplicates and an unrelated edge.
private def row (expected : List Triple) : Option ClassExpr := do
  let xs := typeTriple (.iri c) owlClass :: (expected.reverse ++ expected)
  let ⟨expr, ts⟩ ← classExpr a xs "x"
  guard (ts.val.all expected.contains && expected.all ts.val.contains)
  return expr

-- Table 15 gives specific values to empty lists and collapses a
-- singleton conjunction or disjunction to its assigned class.
#guard match row (root owlIntersectionOf (.iri rdfNil)) with
  | some (.cls x) => x == owlThing
  | _ => false
#guard [owlUnionOf, owlOneOf].all fun p =>
  match row (root p (.iri rdfNil)) with
  | some (.cls x) => x == owlNothing
  | _ => false
#guard [owlUnionOf, owlIntersectionOf].all fun p =>
  match row (one p (.bnode "nested")) with
  | some (.complement (.cls x)) => x == c
  | _ => false

-- ObjectOneOf uses individual IRIs independently of class assignments.
#guard match row (one owlOneOf (.iri i)) with
  | some (.oneOf [.named x]) => x == i
  | _ => false
#guard match row (two owlOneOf (.iri j) (.iri i)) with
  | some (.oneOf [.named x, .named y]) => x == j && y == i
  | _ => false

private def intersection := two owlIntersectionOf (.bnode "nested") (.iri c)
#guard match row intersection with
  | some (.intersection [.complement (.cls x), .cls y]) => x == c && y == c
  | _ => false
#guard match row (two owlUnionOf (.iri c) (.bnode "nested")) with
  | some (.union [.cls x, .complement (.cls y)]) => x == c && y == c
  | _ => false
-- The mapping counts list positions. Structural arity is checked later.
#guard match row (two owlUnionOf (.iri c) (.iri c)) with
  | some (.union [.cls x, .cls y]) => x == c && y == c
  | _ => false
#guard match row (three (.iri c)) with
  | some (.union [.cls x, .complement (.cls y), .cls z]) => x == c && y == c && z == c
  | _ => false
#guard match row (root owlComplementOf (.bnode "nested")) with
  | some (.complement (.complement (.cls x))) => x == c
  | _ => false

private def reject (xs : List Triple) := (classExpr a xs "x").isNone
private def lit : Term := .literal (Literal.string "v")

-- Missing assignments, wrong argument shapes, missing and extra list edges.
#guard reject [typeTriple (.bnode "x") owlClass]
#guard reject (root owlComplementOf (.iri i))
#guard reject (root owlComplementOf lit)
#guard reject (one owlComplementOf (.iri c))
#guard reject (root owlUnionOf (.iri c))
#guard reject (one owlIntersectionOf (.iri i))
#guard reject (two owlUnionOf (.iri c) (.bnode "unknown"))
#guard reject (three (.iri i))
#guard reject (two owlIntersectionOf (.iri c) lit)
#guard reject (one owlOneOf (.bnode "nested"))
#guard reject (two owlOneOf (.iri i) lit)
#guard reject (root owlIntersectionOf (.bnode "missing"))
#guard reject (⟨.bnode "u", rdfRest, .iri rdfNil⟩ :: intersection)
#guard reject (root owlOneOf (.bnode "u") ++ cell "u" (.iri i) (.bnode "u"))

theorem intersection_derivation : ClassRule a "x" (.intersection [.complement (.cls c), .cls c])
    (.ofList intersection) :=
  ((classExpr a intersection "x").get (by rfl)).2.property

theorem singleton_derivation : ClassRule a "x" (.cls c) (.ofList (one owlUnionOf (.iri c))) :=
  ((classExpr a (one owlUnionOf (.iri c)) "x").get (by rfl)).2.property

-- The caller must verify every proposed triple before using the row.
-- The operand edge alone can never be a complete class rule footprint.
theorem operand_alone (expr : ClassExpr) :
    ¬ ClassRule a "x" expr (.ofList [⟨.bnode "x", owlComplementOf, .iri c⟩]) := by
  intro rule
  have h := rule.type_mem
  simp only [GraphDen.mem_ofList] at h
  revert h
  decide +kernel

#print axioms operand_alone
#print axioms intersection_derivation
#print axioms singleton_derivation

end L4Factoidal.OWL.Mapping.Match.ClassCheckTests
