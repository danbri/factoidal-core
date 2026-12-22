/-
A single choice of datatype semantics works for all four previously
conditional readings. No choice is made per document. The four shape
checks here are regression controls, separate from classification.
-/
import L4Factoidal.OWL.JointFragments
import L4Factoidal.OWL.JointXmlReadingTests
import L4Factoidal.OWL.DirectPatternClashTests
import L4Factoidal.OWL.XmlContentCheckTests
import L4Factoidal.OWL.XmlCanonicalCheckTests
import L4Factoidal.OWL.DirectTestInputs

namespace L4Factoidal.OWL.JointFragments.Tests
open Struct Conformance RdfBased.JointDatatypes
open JointLiteralScope.Tests (diagram first203 second203 first204 second204 fp203 fp204)
open JointXmlReadingTests (input fp202 check202 check203 check204)
open XmlContentCheck.Tests (valid202 valid203 valid204)
open XmlCanonicalCheck.Tests (literalFS)

/-- These tasks require only the premise. -/
def Result (o : Options) (p : Struct.Ontology) (t : Task) : Prop :=
  StructuralCheck.InScope (JointScope.vocab o) p ∧
  Task.ValidReading (JointScope.vocab o) t (fun _ => p.written.axioms)

variable {o : Options} (law : Laws o) {p : Struct.Ontology}
include law

theorem diagram_model (read : check202 p = true) : Result o p .consistency :=
  JointXmlReadingTests.case202 o (law.content _ valid202) read

theorem whitespace_clash (read : check203 p = true) : Result o p .inconsistency :=
  JointXmlReadingTests.case203 o (law.content _ valid203.1) (law.content _ valid203.2) read

theorem text_clash (read : check204 p = true) : Result o p .inconsistency :=
  JointXmlReadingTests.case204 o (law.content _ valid204.1) (law.content _ valid204.2) read

theorem pattern_clash (read : DirectPatternClashTests.check p = true) :
    Result o p .inconsistency :=
  DirectPatternClashTests.sound o law.supports read

/-- Admitting the canonical forest fragment does not rescue an
explicit typed string with the wrong start-tag separator. -/
theorem refused : ¬ (JointScope.vocab o).literals literalFS :=
  XmlCanonicalCheck.Tests.not_in_scope o law.start

omit law in
theorem simultaneous (base : Options) (b : String) :
    let q := witness base
    Result q (input fp202 b [diagram]) .consistency ∧
    Result q (input fp203 b [first203,second203]) .inconsistency ∧
    Result q (input fp204 b [first204,second204]) .inconsistency ∧
    Result q DirectPatternClashTests.fixture .inconsistency ∧
    ¬ (JointScope.vocab q).literals literalFS := by
  have h := witness_laws base
  exact ⟨diagram_model h (JointXmlReadingTests.check_input _ _ _),
    whitespace_clash h (JointXmlReadingTests.check_input _ _ _),
    text_clash h (JointXmlReadingTests.check_input _ _ _),
    pattern_clash h DirectPatternClashTests.check_fixture, refused h⟩

#guard check (input fp202 "a" [diagram])
#guard check (input fp203 "x" [first203,second203])
#guard check (input fp204 "y" [first204,second204])
#guard check DirectPatternClashTests.fixture
#guard !JointScope.check (input fp202 "a" [diagram])
#guard !JointScope.check DirectPatternClashTests.fixture
#guard !check (input fp202 "a" [literalFS.val.lexicalForm])
#guard !check (input fp202 "a" [diagram,"<x/>"])
#guard !covers (.langtag "en")
#guard !covers .unsupported

#print axioms diagram_model
#print axioms whitespace_clash
#print axioms text_clash
#print axioms pattern_clash
#print axioms refused
#print axioms simultaneous
end L4Factoidal.OWL.JointFragments.Tests
