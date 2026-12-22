import L4Factoidal.OWL.IntegerRangeWitness

/-! Positive checks supply an interpretation. Negative checks here mean
that this particular search did not find a witness. -/
namespace L4Factoidal.OWL.IntegerRangeWitness.Tests
open L4Factoidal.RDF Struct Struct.DL.DatatypeVocabulary

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def x := Individual.named ⟨"urn:x",rfl⟩
private def byte : WfIri := ⟨xsd "byte",rfl⟩
private def short : WfIri := ⟨xsd "short",rfl⟩
private def int : WfIri := ⟨xsd "int",rfl⟩
private def ubyte : WfIri := ⟨xsd "unsignedByte",rfl⟩
private def uint : WfIri := ⟨xsd "unsignedInt",rfl⟩
private def ulong : WfIri := ⟨xsd "unsignedLong",rfl⟩
private def pos : WfIri := ⟨xsd "positiveInteger",rfl⟩
private def neg : WfIri := ⟨xsd "negativeInteger",rfl⟩
private def decl := Axiom.declaration [] .dataProperty p
private def ran (t : WfIri) := Axiom.dataPropertyRange [] p (.datatype t)
private def lower (n : Nat) := Axiom.classAssertion [] (.dataMinCard n p none) x
private def upper (n : Nat) := Axiom.classAssertion [] (.dataMaxCard n p none) x
private def exact (n : Nat) := Axiom.classAssertion [] (.dataExactCard n p none) x
private def byteAt (s : String) := Axiom.dataPropertyAssertion [] p x ⟨⟨s,byte,none,none⟩,rfl⟩
private def decimalAt (s : String) := Axiom.dataPropertyAssertion [] p x ⟨⟨s,xsdDecimal,none,none⟩,rfl⟩
private def full := [ran byte,ran uint,exact 128]
private def spare := [ran byte,ran uint,exact 127]

-- Full blocks, incompatible bounds, independent counts and a demand
-- too large for practical enumeration.
#guard consistent [decl,ran byte,exact 256]
#guard consistent full
#guard consistent (full.reverse ++ full)
#guard consistent [ran ulong,exact 18446744073709551616]
#guard consistent [ran byte,lower 18,upper 20,lower 20]
#guard consistent [ran pos,lower 3]
#guard consistent [ran neg,lower 3]
#guard consistent [ran pos,ran neg,exact 0]
#guard consistent [ran uint,.classAssertion [] (.dataExactCard 128 p (some (.datatype byte))) x]
#guard consistent [ran byte,exact 256,.classAssertion [] (.dataExactCard 7 q none) x]
#guard !consistent [ran byte,exact 257]
#guard !consistent [ran byte,ran uint,exact 129]
#guard !consistent [ran neg,ran pos,lower 1]
#guard !consistent [lower 2,upper 1]
#guard !consistent [exact 2,exact 3]
#guard !consistent [exact 1,.classAssertion [] (.cls DS.nothing) x]
#guard !consistent [.classAssertion [] (.dataMinCard 1 DS.bottomData none) x]

-- One free place permits omitting an interior point, the first point
-- or the last point. Numeric aliases name the same data value.
#guard negative spare [byteAt "5"]
#guard negative spare [decimalAt "+005.00"]
#guard negative spare [byteAt "0"]
#guard negative spare [byteAt "127"]
#guard negative (spare ++ spare.reverse) [decl,byteAt "5",byteAt "5"]
#guard negative full [byteAt "-1"]
#guard negative full [.dataPropertyAssertion [] q x ⟨⟨"5",byte,none,none⟩,rfl⟩]
#guard !negative full [byteAt "5"]
#guard !negative full [decimalAt "5.00"]
#guard !negative [ran byte,exact 256] [byteAt "-128"]
#guard !negative spare [byteAt "128"]
#guard !negative spare [decimalAt "0.25"]
#guard !negative [ran byte,exact 257] [byteAt "5"]
#guard !negative spare [decl]

-- Refuting a universal range restriction requires an actual edge.
#guard negative [ran short] [ran ubyte]
#guard negative [ran byte] [ran pos]
#guard negative [ran neg] [ran uint]
#guard !negative [ran byte] [ran short]
#guard !negative [ran short] [ran int]
#guard !negative [ran byte,exact 0] [ran pos]
#guard !negative [ran short] [.dataPropertyRange [] DS.bottomData (.datatype ubyte)]
#guard !negative spare [.dataPropertyAssertion [] DS.topData x ⟨⟨"5",byte,none,none⟩,rfl⟩]

end L4Factoidal.OWL.IntegerRangeWitness.Tests
