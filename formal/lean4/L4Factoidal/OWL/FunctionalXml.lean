/-
OWL 2 Structural Specification (2012), §§2.1, 4.8 and 5.7.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

The XML diagnostic examines the expanded datatype and lexical form
of a positive or negative data property assertion. Both are preserved
by structural identity even if axiom annotations are reordered.
-/
import L4Factoidal.OWL.JointScopeRefusal

namespace L4Factoidal.OWL.FunctionalCheck
open Struct Struct.Structural RdfBased.JointDatatypes

/-- Scope obstruction.
Says: a rejected XML assertion excludes every family with this root
identity, under the stated canonical XML requirement.
Does not say: every malformed literal is detected, or that an
occurrence confined to an annotation fails logical scope. -/
theorem xml_conditions {Id : Type} {F : DL.Family Id} {root : Id}
    {p : Struct.Ontology} {s : String} {o : Options}
    (law : DS.XmlLiteral.CanonicalStart o.xml)
    (same : ontologyId (F.doc root) = ontologyId p.written)
    (bad : s ∈ JointScope.rejectedXml p) :
    ¬ F.Conditions (direct o) root := by
  intro ok
  rw [JointScope.rejectedXml, List.mem_eraseDups, List.mem_filterMap] at bad
  obtain ⟨a,mem,hit⟩ := bad
  have present : (ontologyId (F.doc root)).axioms (axiomId a) := by
    rw [same]
    exact ⟨a,mem,rfl⟩
  obtain ⟨b,member,eq⟩ := present
  have valid := ok.atRoot.source.logical b member
  cases a <;> try contradiction
  all_goals
    rename_i _ _ _ lit
    change (if XmlCanonicalCheck.reject lit then some lit.val.lexicalForm else none) = some s at hit
    have rejected := (Option.ite_none_right_eq_some.mp hit).1
    cases b <;> simp only [axiomId, AxiomId.dataPropertyAssertion.injEq,
      AxiomId.negativeDataPropertyAssertion.injEq] at eq <;> try contradiction
    rw [DS.Scope.axiom] at valid
    apply XmlCanonicalCheck.sound o law _ valid.2.2
    rw [XmlCanonicalCheck.reject, show DS.literalTerm _ = DS.literalTerm lit from
      congrArg Prod.fst eq.2.2.2]
    exact rejected

#print axioms xml_conditions
end L4Factoidal.OWL.FunctionalCheck
