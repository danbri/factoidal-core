/-
Compare the RDF Semantics 2004 §5.1 erratum and §7.4 xsd 1a/1b.
The concrete datatype map in Model.Toy is solely a test fixture.
-/
import L4Factoidal.OWL.RdfBased.StringCoverage
import L4Factoidal.OWL.RdfBased.PlainVocabulary
import L4Factoidal.OWL.RdfBased.Model.Tests

namespace L4Factoidal.OWL.RdfBased.StringCoverageTests
open L4Factoidal.RDF Spec2004 RL VocabularyTables StringCoverage
open Model.Toy

theorem forward (multiple : Bool) : Closed (spec absolute .corrected) (effective .corrected) .xsd1a :=
  StringCoverage.corrected (interpretation .corrected multiple) rfl

/-- The corrected model satisfies the typed triple. Shrinking only
the plain part of its vocabulary leaves that truth intact and blocks
the reverse entailment. This also demonstrates consistency. -/
theorem reverse_fails (multiple : Bool) (n : Nat) :
    ¬ Rdf2004.Entails (spec absolute .corrected) multiple
      (· = typed n) (· = bare n) := by
  have sat := bare_consistent .corrected multiple n
  obtain ⟨v,i,l,p,e,sem,holds⟩ := sat
  have typedSat := (entails_string_iff .corrected multiple n).mpr rfl v i l p e sem holds
  have ok : Rdf2004.Consistent (spec absolute .corrected) multiple (· = typed n) :=
    ⟨v,i,l,p,e,sem,typedSat⟩
  apply PlainVocabulary.missing ok (a := ⟨spell n,none⟩)
  · rintro ⟨t,ht,eq⟩
    change t = ⟨.iri owlThing,owlTopDataProperty,.typed ⟨spell n,xsdString⟩⟩ at ht
    subst t
    cases eq
  · exact ⟨_,rfl,rfl⟩

/-- In a model whose vocabulary has the additional coverage for
xsd 1b, any satisfied typed edge yields the corresponding plain edge. -/
theorem reverse_with_coverage {A : Type} {D : Rdf2004.Specification A} {m : Bool}
    {v : Vocabulary} {i : RDF.Interp} {l : Assignment i} {p : Parameters i} {e : A → i.idom}
    (model : Rdf2004.Interpretation D m v l p e) (closed : Closed D v .xsd1b)
    {s : String} {x : A} (read : (D.ref.meaning xsdString).lexical s = some x)
    (a : Subject) (q : WfIri) :
    Spec2004.Satisfies v l (Graph2004.singleton ⟨a,q,.typed ⟨s,xsdString⟩⟩) →
    Spec2004.Satisfies v l (Graph2004.singleton ⟨a,q,.plain ⟨s,none⟩⟩) :=
  under_closure read .xsd1b a q _ _ _ _ _ model closed

#print axioms forward
#print axioms reverse_fails
#print axioms reverse_with_coverage
end L4Factoidal.OWL.RdfBased.StringCoverageTests
