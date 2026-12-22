import L4Factoidal.OWL.IntegerRangeCheck

/-! Regression controls for finite covers of integer data ranges.
A rejected goal or a missed clash gives no semantic conclusion. -/
namespace L4Factoidal.OWL.IntegerRangeCheck.Tests
open L4Factoidal.RDF Struct Struct.DL.DatatypeVocabulary

private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def x := Individual.named ⟨"urn:x", rfl⟩
private def y := Individual.named ⟨"urn:y", rfl⟩
private def byte : WfIri := ⟨xsd "byte", rfl⟩
private def short : WfIri := ⟨xsd "short", rfl⟩
private def int : WfIri := ⟨xsd "int", rfl⟩
private def ushort : WfIri := ⟨xsd "unsignedShort", rfl⟩
private def ubyte : WfIri := ⟨xsd "unsignedByte", rfl⟩
private def uint : WfIri := ⟨xsd "unsignedInt", rfl⟩
private def ulong : WfIri := ⟨xsd "unsignedLong", rfl⟩
private def nonneg : WfIri := ⟨xsd "nonNegativeInteger", rfl⟩
private def nonpos : WfIri := ⟨xsd "nonPositiveInteger", rfl⟩
private def pos : WfIri := ⟨xsd "positiveInteger", rfl⟩
private def neg : WfIri := ⟨xsd "negativeInteger", rfl⟩
private def dt := DataRange.datatype
private def ran (t : WfIri) := Axiom.dataPropertyRange [] p (dt t)
private def lit (t : WfIri) (s : String) (h : literalWf ⟨s,t,none,none⟩ = true := by rfl) :
    WfLiteral := ⟨⟨s,t,none,none⟩, h⟩
private def atX := Axiom.dataPropertyAssertion [] p x
private def exact (n : Nat) := Axiom.classAssertion [] (.dataExactCard n p none) x
private def lower (n : Nat) (t : WfIri) :=
  Axiom.classAssertion [] (.dataMinCard n p (some (dt t))) x
private def existsAt (t : WfIri) := Axiom.classAssertion [] (.dataSomeValuesFrom [p] (dt t)) x
private def decl := Axiom.declaration [] .dataProperty p

-- A target integer range contains the entire cover when both endpoints
-- belong to it. Repetition and permutation are immaterial.
#guard check [ran byte] [ran short]
#guard check [ran short,ran uint] [ran ushort]
#guard check [ran nonneg,ran nonpos] [ran short]
#guard check [decl,ran uint,ran short,ran uint] [ran ushort,decl,ran ushort]
#guard check [ran byte,ran nonneg] [ran ubyte,ran int,ran xsdInteger]
#guard !check [ran short] [ran ubyte]
#guard !check [ran short] [ran ushort]
#guard !check [ran uint] [ran ushort]
#guard !check [ran short,.dataPropertyRange [] q (dt uint)] [ran ushort]
#guard !check [ran byte] [ran short,ran ubyte]
#guard !check [ran byte] [.dataPropertyRange [] q (dt short)]
#guard !check [ran xsdDecimal] [ran int]

-- Existence plus a singleton intersection forces a literal value.
-- Datatype membership and lexical validity matter for the conclusion.
private def zero := [ran nonneg,existsAt nonpos]
#guard check zero [atX (lit int "0")]
#guard check zero.reverse [atX (lit xsdDecimal "-0.00"),atX (lit short "+00")]
#guard check [ran nonpos,existsAt nonneg] [atX (lit xsdInteger "0")]
#guard !check [ran nonneg,ran nonpos] [atX (lit int "0")]
#guard !check zero [atX (lit pos "0")]
#guard !check zero [atX (lit xsdDecimal "0.1")]
#guard !check zero [atX (lit int "1")]
#guard !check zero [.dataPropertyAssertion [] p y (lit int "0")]
#guard !check zero [.dataPropertyAssertion [] q x (lit int "0")]

-- Every qualifying integer is forced at capacity. A lower cardinality
-- bound suffices. An unqualified count below capacity cannot do this.
private def full := [ran byte,ran uint,exact 128]
#guard check full [atX (lit byte "5")]

-- A typed RDF/XML node can contribute a separate Thing assertion.
-- A nontrivial class assertion still needs its own proof.
private def top := Axiom.classAssertion [] (.cls DS.thing) x
#guard !check full [top]
#guard check full [top,atX (lit byte "5")]
#guard check zero [atX (lit int "0"),top]
#guard !check zero [atX (lit int "0"),.classAssertion [] (.cls q) x]
#guard !check [ran byte,ran uint,exact 127] [top,atX (lit byte "5")]
#guard check (full ++ full.reverse) [atX (lit int "0"),atX (lit ushort "127")]
#guard check [ran uint,lower 128 byte] [atX (lit int "5")]
#guard check [ran byte,exact 256] [atX (lit short "-128")]
#guard check [ran ulong,exact 18446744073709551616] [atX (lit ulong "18446744073709551615")]
#guard !check full [atX (lit int "128")]
#guard !check full [atX (lit int "-1")]
#guard !check [ran byte,ran uint,exact 127] [atX (lit byte "5")]
#guard !check [ran byte,ran uint,exact 128] [atX (lit byte "128")]

-- The count exceeds capacity strictly, including when the cover is empty.
#guard clash [ran byte,exact 257]
#guard clash [ran byte,ran uint,exact 129]
#guard clash [ran uint,lower 129 byte]
#guard clash [ran pos,existsAt nonpos]
#guard clash [ran nonneg,existsAt neg]
#guard clash [ran nonneg,ran nonpos,exact 2]
#guard !clash [ran byte,exact 256]
#guard !clash full
#guard !clash [ran neg,ran nonneg,exact 0]
#guard !clash [ran byte,.dataPropertyRange [] q (dt uint),exact 129]
#guard !clash [ran xsdInteger,exact 1000000000000000000000]

end L4Factoidal.OWL.IntegerRangeCheck.Tests
