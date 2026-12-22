/-
Conditional comparison of standalone parsed OWL 2 documents.
OWL 2 Structural Specification §§4.3 and 5.7 (2012), Direct Semantics
Table 10, and rdf:PlainLiteral (second edition), §§2–3.

Under the string datatype laws, a positive or negative property assertion
has the same truth value for a valid xsd:string and the corresponding
untagged rdf:PlainLiteral. This test exploits that fact only at the
assertion's literal slot. It leaves OWL structural identity unchanged.
-/
import L4Factoidal.OWL.AxiomAlignment
import L4Factoidal.OWL.StringSemantics

namespace L4Factoidal.OWL.StringAxiomAlignment
open L4Factoidal.RDF Struct DS.Strings

private def representative (l : WfLiteral) : WfLiteral :=
  let s := l.val.lexicalForm
  if l = Literal.string s ∧ Text s then plain s else l

private def replaceString : Axiom → Axiom
  | .dataPropertyAssertion ann p i l => .dataPropertyAssertion ann p i (representative l)
  | .negativeDataPropertyAssertion ann p i l =>
    .negativeDataPropertyAssertion ann p i (representative l)
  | a => a

private def rewriteAssertions (p : Ontology) : Ontology :=
  { p with axioms := p.axioms.map replaceString }

/-- Reject unresolved imports. Compare logical axiom sets after the
single value-preserving substitution. A false result is inconclusive. -/
def check (p q : Ontology) : Bool :=
  (AxiomAlignment.check (rewriteAssertions p) (rewriteAssertions q)).accepts

theorem no_imports {p q : Ontology} (ok : check p q = true) :
    p.imports = [] ∧ q.imports = [] := by
  obtain ⟨hp, hq, _⟩ := AxiomAlignment.accepts_iff.mp ok
  exact ⟨hp, hq⟩

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    (I : DS.Interpretation v Obj Data) (laws : DS.Strings.Laws D)

include laws in
private theorem sameValue (l : WfLiteral) :
    I.literal (representative l) = I.literal l := by
  unfold representative
  dsimp only
  split
  · rename_i h
    exact ((laws.literal_string_plain_iff I h.2 h.2).mpr rfl).symm.trans
      (congrArg I.literal h.1.symm)
  · rfl

include laws in
private theorem holds_iff (a : Axiom) :
    I.holds (replaceString a) ↔ I.holds a := by
  unfold replaceString
  split <;> first | rfl | simp only [DS.Interpretation.holds, sameValue I laws]

include laws in
/-- One simultaneous assignment is preserved across all axioms. -/
private theorem model_iff (p : Ontology) :
    I.Model (rewriteAssertions p).written.axioms ↔ I.Model p.written.axioms := by
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨σ, fun a ha => (holds_iff (I.reassign σ) laws a).mp ?_⟩
    exact h _ (List.mem_map_of_mem ha)
  · rintro ⟨σ, h⟩
    refine ⟨σ, ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (holds_iff (I.reassign σ) laws b).mpr (h b hb)

/-- Agreement is conditional on the two specified string datatypes.
Document validity, DL restrictions and reader fidelity remain separate. -/
theorem equivalent (v : DS.Vocabulary D) (laws : DS.Strings.Laws D) {p q : Ontology}
    (ok : check p q = true) : DS.Equivalent v p.written.axioms q.written.axioms := by
  have eq := AxiomAlignment.equivalent v ok
  constructor
  · intro U W J hp
    exact (model_iff J laws q).mp (eq.1 U W J ((model_iff J laws p).mpr hp))
  · intro U W J hq
    exact (model_iff J laws p).mp (eq.2 U W J ((model_iff J laws q).mpr hq))

#print axioms no_imports
#print axioms equivalent

end L4Factoidal.OWL.StringAxiomAlignment
