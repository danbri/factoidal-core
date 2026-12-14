import L4Factoidal.OWL.MappingDataCheck

/-! Executable examples for OWL 2 Mapping Tables 12 and 14. -/
namespace L4Factoidal.OWL.Mapping.Match.DataCheckTests
open L4Factoidal.RDF Struct

private def lo : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#minInclusive", rfl⟩
private def hi : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#maxExclusive", rfl⟩
private def zero : WfLiteral := ⟨⟨"0", xsdInteger, none, none⟩, rfl⟩
private def ten : WfLiteral := ⟨⟨"10", xsdInteger, none, none⟩, rfl⟩

private def a : Assignments where
  CE := fun _ => none
  DR := fun s => match s with
    | .iri i => if i == xsdInteger || i == xsdDecimal then some (.datatype i) else none
    | .bnode "nested" => some (.oneOf [zero])
    | _ => none
  OPE := fun _ => none
  DPE := fun _ => none
  AP := fun _ => none

private def root (ty p : WfIri) (o : Term) : List Triple :=
  [typeTriple (.bnode "d") ty, ⟨.bnode "d", p, o⟩]

private def one (y : Term) : List Triple :=
  [⟨.bnode "last", rdfFirst, y⟩, ⟨.bnode "last", rdfRest, .iri rdfNil⟩]

private def two (x y : Term) : List Triple :=
  ⟨.bnode "head", rdfFirst, x⟩ :: ⟨.bnode "head", rdfRest, .bnode "last"⟩ :: one y

private def read (xs : List Triple) := (dataRange a xs "d").map (·.1)

private def pair (p : WfIri) (y : Term) :=
  root rdfsDatatype p (.bnode "head") ++ two (.iri xsdInteger) y

#guard match read (pair owlIntersectionOf (.iri xsdDecimal)) with
  | some (.intersection [.datatype i, .datatype j]) => i == xsdInteger && j == xsdDecimal
  | _ => false
#guard match read (pair owlUnionOf (.bnode "nested")) with
  | some (.union [.datatype i, .oneOf [l]]) => i == xsdInteger && l == zero
  | _ => false
-- Positions count even when DR assigns the same range to both.
#guard match read (pair owlUnionOf (.iri xsdInteger)) with
  | some (.union [.datatype i, .datatype j]) => i == xsdInteger && i == j
  | _ => false
#guard (read (pair owlUnionOf (.bnode "unknown"))).isNone
#guard (read (pair owlIntersectionOf (.literal ten))).isNone
#guard (read (root rdfsDatatype owlUnionOf (.bnode "last") ++ one (.iri xsdInteger))).isNone

private def complement := root rdfsDatatype owlDatatypeComplementOf (.bnode "nested")
#guard match read complement with
  | some (.complement (.oneOf [l])) => l == zero
  | _ => false
#guard (read complement.tail).isNone
#guard (read (root rdfsDatatype owlDatatypeComplementOf (.bnode "unknown"))).isNone

#guard [rdfsDatatype, owlDataRange].all fun ty =>
  match read (root ty owlOneOf (.bnode "last") ++ one (.literal ten)) with
  | some (.oneOf [l]) => l == ten
  | _ => false
#guard (read (root rdfsDatatype owlOneOf (.bnode "last") ++ one (.iri xsdInteger))).isNone
#guard (read (root rdfsDatatype owlOneOf (.iri rdfNil))).isNone
#guard match read (root owlDataRange owlOneOf (.iri rdfNil)) with
  | some (.complement (.datatype i)) => i == DS.rdfsLiteral
  | _ => false

private def bounds (h : Term) : List Triple :=
  root rdfsDatatype owlOnDatatype (.iri xsdInteger) ++ [⟨.bnode "d", owlWithRestrictions, h⟩]

private def lower : Triple := ⟨.bnode "lower", lo, .literal zero⟩
private def upper : Triple := ⟨.bnode "upper", hi, .literal ten⟩
private def region := bounds (.bnode "head") ++ two (.bnode "lower") (.bnode "upper")
private def interval := region ++ [lower, upper]

-- Reordering, duplicate triples and unrelated edges leave the facet
-- order and the exact consumed graph intact.
#guard match dataRange a (lower :: typeTriple (.iri hi) owlClass :: interval.reverse) "d" with
  | some ⟨.restriction i [(p, l), (q, u)], ts⟩ =>
    i == xsdInteger && p == lo && q == hi && l == zero && u == ten &&
    interval.all ts.val.contains && ts.val.all interval.contains
  | _ => false

#guard (read (region ++ [lower])).isNone
#guard (read (⟨.bnode "lower", lo, .literal ten⟩ :: interval)).isNone
#guard (read (bounds (.bnode "last") ++ one (.iri lo) ++ [⟨.iri lo, lo, .literal zero⟩])).isNone
#guard (read (bounds (.bnode "last") ++ one (.bnode "lower") ++
  [⟨.bnode "lower", lo, .iri xsdInteger⟩])).isNone
-- The restriction pattern itself has no lower bound. Structural
-- validity is a separate test (see restriction_arity_iff).
#guard match read (bounds (.iri rdfNil)) with
  | some (.restriction i []) => i == xsdInteger
  | _ => false

-- Two occurrences of the same node may use two different facet
-- edges. Duplicate input triples do not create extra choices.
private def repeated := bounds (.bnode "head") ++ two (.bnode "lower") (.bnode "lower")
private def second : Triple := ⟨.bnode "lower", hi, .literal ten⟩
#guard match dataRange a (repeated ++ [lower, lower, second]) "d" with
  | some ⟨.restriction i fs, ts⟩ =>
    i == xsdInteger && fs.length == 2 && fs.contains (lo, zero) && fs.contains (hi, ten) &&
    ts.val.contains lower && ts.val.contains second
  | _ => false
-- When there is only one edge both positions must use it.
#guard match read (repeated ++ [lower]) with
  | some (.restriction _ fs) => fs == [(lo, zero), (lo, zero)]
  | _ => false
#guard (read (repeated ++ [lower, second, ⟨.bnode "lower", lo, .literal ten⟩])).isNone

theorem interval_derivation :
    DataRule a "d" (.restriction xsdInteger [(lo, zero), (hi, ten)])
      (.ofList interval) (.ofList interval) :=
  ((dataRange a interval "d").get (by rfl)).2.property

#print axioms interval_derivation

end L4Factoidal.OWL.Mapping.Match.DataCheckTests
