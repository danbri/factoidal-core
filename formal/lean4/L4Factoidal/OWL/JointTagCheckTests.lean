/-
Compare raw abbreviations and expanded lexical forms. The first two
invalid tags live on the shared carrier but must fail before expansion.
-/
import L4Factoidal.OWL.JointTagCheck
import L4Factoidal.OWL.JointLiteralScopeTests

namespace L4Factoidal.OWL.JointTagCheck.Tests
open L4Factoidal.RDF DS JointLiteralScope.Tests

private def emptyTag : WfLiteral := ⟨⟨"v",rdfLangString,some "",none⟩,rfl⟩
private def extraAt : WfLiteral := ⟨⟨"v",rdfLangString,some "x@en",none⟩,rfl⟩
private def finalAt : WfLiteral := ⟨⟨"v",rdfLangString,some "x@",none⟩,rfl⟩
private def privateTag : WfLiteral := ⟨⟨"v",rdfLangString,some "x-private",none⟩,rfl⟩
private def dir : WfLiteral := ⟨⟨"v",rdfDirLangString,some "en",some .rtl⟩,rfl⟩
private def assertion (l : WfLiteral) : Struct.Ontology :=
  { axioms := [.dataPropertyAssertion [] ⟨"urn:p",rfl⟩ (.named ⟨"urn:s",rfl⟩) l] }

#guard expanded emptyTag == some (.text "v")
#guard expanded extraAt == some (.tagged "v@x" "en")
#guard expanded finalAt == some (.text "v@x")
#guard read emptyTag == none
#guard read extraAt == none
#guard read finalAt == none
#guard read privateTag == none
#guard read dir == none
#guard read wine == some (.tagged "wine" "en")
#guard read vin == some (.tagged "vin" "fr")
#guard read plainFS == some (.tagged "No use of rdf:PlainLiteral in old rdf serializations" "en")
#guard read (Literal.string "a@en") == some (.text "a@en")
#guard !JointScope.check (assertion emptyTag)
#guard !JointScope.check (assertion finalAt)
#guard !check (assertion emptyTag)
#guard !check (assertion extraAt)
#guard !check (assertion finalAt)
#guard !check (assertion privateTag)
#guard !check (assertion dir)
#guard !JointFragments.check (assertion wine)
#guard check (assertion wine)
#guard check (assertion vin)
#guard check (assertion plainFS)

theorem malformed (v : Bcp47.Edition) (x : Strings.Value) :
    ¬ Strings.DenotesForm v extraAt x ∧ ¬ Strings.DenotesForm v emptyTag x := by
  rw [← read_iff,← read_iff]
  rw [show read extraAt = none by decide +kernel,show read emptyTag = none by decide +kernel]
  simp

#print axioms malformed
end L4Factoidal.OWL.JointTagCheck.Tests
