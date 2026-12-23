/-
OWL 2 Conformance (2012), §§3.1.2.3–4.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

An Approved inconsistency label and an Approved consistency label.
Both RDF/XML projections have models. The separate functional forms
and the control with rdf:nil have independent proofs.
-/
import L4Factoidal.OWL.RdfBased.OpenEnumeration
import L4Factoidal.OWL.RdfBased.RationalPremises
import L4Factoidal.OWL.RdfBased.TestInputs

namespace L4Factoidal.OWL.RdfBased.OpenEnumeration.Tests
open L4Factoidal.RDF Spec2004 RL RationalPremises JointDatatypes

def task : Example → Conformance.Task
  | .half => .inconsistency
  | .third => .consistency

set_option maxHeartbeats 4000000 in
/-- Model certificate.
Says: the checker succeeds on both unmodified graphs.
Does not say: all presentations of a test express the same ontology. -/
theorem accepted (e : Example) : checkGraph (.ofList (premise e)) = true := by
  cases e <;> decide +kernel

/-- Catalogue comparison.
Says: the published RDF/XML graphs are consistent, so only the
second label is valid. Both have preimages and the result holds
for every preimage, for either tuple option and both RDF readings.
Does not say: an arbitrary external datatype map supplies these values. -/
theorem original {o : Options} (xml : Model.Expanded.XmlPair o) (r : Reading)
    (multiple : Bool) (e : Example) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList (premise e)) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList (premise e) →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      g.Valid D.syntaxRules ∧ Rdf2004.Consistent D multiple (· = g) ∧
      (Rdf2004.ValidReading D multiple (task e) (· = g) (fun _ => False) ↔ e = .third) := by
  obtain ⟨existsGraph,all⟩ := checkGraph_sound xml r multiple (accepted e)
  refine ⟨existsGraph,?_⟩
  intro g pg projection D
  obtain ⟨valid,sat⟩ := all g pg projection
  refine ⟨valid,sat,?_⟩
  cases e
  · exact ⟨fun no => (no sat).elim,fun eq => by contradiction⟩
  · exact ⟨fun _ => rfl,fun _ => sat⟩

-- A model must satisfy all statements, including other rest edges
-- and additional literal occurrences. Declining a graph gives no answer.
#guard !check (premise .half rdfNil)
#guard !check (premise .third rdfNil)
#guard !check (⟨.bnode "b4",rdfRest,.iri rdfNil⟩ :: premise .half)
#guard !check (⟨.bnode "b3",rdfFirst,.literal ⟨⟨"bad",xsdDecimal,none,none⟩,rfl⟩⟩ ::
  premise .half)

-- Other IRIs, blank names, literal values and bounds use the same model.
private def other : List Triple :=
  [⟨.iri ⟨"urn:range",rfl⟩,owlOneOf,.bnode "head"⟩,
   ⟨.bnode "head",rdfFirst,.literal (right .third)⟩,
   ⟨.bnode "head",rdfRest,.iri ⟨"urn:tail",rfl⟩⟩,
   ⟨.bnode "restriction",owlOnProperty,.iri ⟨"urn:role",rfl⟩⟩,
   ⟨.bnode "restriction",owlMinCardinality,
     .literal ⟨⟨"37",xsdNonNegativeInteger,none,none⟩,rfl⟩⟩]
#guard check other
#guard check (other.reverse ++ other)

#print axioms accepted
#print axioms original
end L4Factoidal.OWL.RdfBased.OpenEnumeration.Tests
