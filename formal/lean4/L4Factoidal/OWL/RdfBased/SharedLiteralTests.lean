/-
Agreement of denotations after projection from RDF 2004. Both
syntactic forms may occur together, even on one subject and predicate.
-/
import L4Factoidal.OWL.RdfBased.SharedLiteral

namespace L4Factoidal.OWL.RdfBased.SharedLiteral.Tests
open L4Factoidal.RDF Spec2004

#guard stable (Literal.string "")
#guard stable (Literal.string "a\tβ")
#guard !stable (Literal.string "\x00")

-- An ill-typed integer still has a unique RDF 2004 preimage.
private def bad : WfLiteral := ⟨⟨"1.0",xsdInteger,none,none⟩,rfl⟩
#guard stable bad
#guard !JointReadable.check ⟨bad.val.lexicalForm,bad.val.datatype⟩
#guard stable ⟨⟨"bonjour",rdfLangString,some "fr",none⟩,rfl⟩

private def row (x : Object) : Statement := ⟨.bnode "b",⟨"urn:p",rfl⟩,x⟩
private def both (s : String) : Graph2004 := fun t =>
  t = row (.plain ⟨s,none⟩) ∨ t = row (.typed ⟨s,xsdString⟩)

theorem collision {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {v : Vocabulary} {i : RDF.Interp} {l : Assignment i}
    {p : Parameters i} {embed : JointDatatypes.Domain o → i.idom}
    (model : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
    {s : String} (text : DS.Strings.Text s) (sat : Satisfies v l (both s)) :
    row (.plain ⟨s,none⟩) ≠ row (.typed ⟨s,xsdString⟩) ∧
      l.plain ⟨s,none⟩ = l.typed ⟨s,xsdString⟩ := by
  obtain ⟨cover,a,_⟩ := sat
  have typed : (Object.typed ⟨s,xsdString⟩).Projectable := by
    change xsdString ≠ rdfLangString ∧ xsdString ≠ rdfDirLangString
    decide
  refine ⟨fun eq => (Object.string_collision s).1 (congrArg Statement.o eq),?_⟩
  exact equal model a (x := .plain ⟨s,none⟩) (y := .typed ⟨s,xsdString⟩)
    (px := True.intro) (py := typed) (w := Literal.string s)
    (cover _ (.inl rfl)).2.2 (cover _ (.inr rfl)).2.2 rfl rfl (decide_eq_true text)

#print axioms collision
end L4Factoidal.OWL.RdfBased.SharedLiteral.Tests
