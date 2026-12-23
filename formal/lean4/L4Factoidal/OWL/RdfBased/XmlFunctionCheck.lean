/-
RDF Concepts (2004) §5.1, RDF Semantics (2004) §3.1,
OWL 2 RDF-Based Semantics (2012) §4.2 and Tables 5.1 and 5.13.
https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/#section-XMLLiteral
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#RDFINTERP
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Compare the lexical forms in the RDF graph. Producing them from
parseType="Literal" in a source document is a separate syntax task.
-/
import L4Factoidal.OWL.RdfBased.CardinalityInput
import L4Factoidal.OWL.RdfBased.XmlFunction

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF Spec2004 RL

namespace XmlFunctionCheck

private def xml : Term → Bool
  | .literal w => w.val.datatype == rdfXMLLiteral
  | _ => false

private def different : Term → Term → Bool
  | .literal u,.literal w => u.val.lexicalForm != w.val.lexicalForm
  | _,_ => false

/-- Search only XML literal objects, retaining the source and
property of each occurrence. Neither declaration alone suffices. -/
def clash (xs : List Triple) : Bool :=
  let edges := xs.filter fun t => xml t.o
  (edges.any fun e =>
    decide ((⟨.iri e.p,rdfType,.iri owlFunctionalProperty⟩ : Triple) ∈ xs) &&
    decide ((⟨.iri e.p,rdfType,.iri owlDatatypeProperty⟩ : Triple) ∈ xs) &&
    edges.any fun f => f.s == e.s && f.p == e.p && different e.o f.o) &&
  AliasProjection.compatible xs

variable {xs ys : List Triple}

theorem clash_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : clash xs = clash ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [clash,List.any_eq_true,Bool.and_eq_true,List.mem_filter,decide_eq_true_eq,
    AliasProjection.compatible_congr same,same]

/-- Only the XML occurrences need unique preimages. A plain string
elsewhere in the graph can have ambiguous RDF 2004 projections. -/
private theorem original {g : Graph2004} {pg : g.Projectable}
    (proj : g.project pg = .ofList xs) {s : Subject} {q : WfIri} {w : WfLiteral}
    (hit : (⟨s,q,.literal w⟩ : Triple) ∈ xs) (dt : w.val.datatype = rdfXMLLiteral) :
    g ⟨s,q,.typed ⟨w.val.lexicalForm,rdfXMLLiteral⟩⟩ := by
  rw [← GraphDen.mem_ofList,← proj,Graph2004.mem_project_iff] at hit
  obtain ⟨⟨u,k,obj⟩,ht,eq⟩ := hit
  obtain ⟨es,ep,eo⟩ := Triple.mk.inj eq
  subst s q
  rcases obj with _ | _ | ⟨_,_ | _⟩ | ⟨_,d⟩
  · contradiction
  · contradiction
  · cases eo
    exact ((by decide : xsdString ≠ rdfXMLLiteral) dt).elim
  · cases eo
    exact ((by decide : rdfLangString ≠ rdfXMLLiteral) dt).elim
  · cases eo
    change d = rdfXMLLiteral at dt
    subst d
    exact ht

theorem inconsistent {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    (ok : clash xs = true) {g : Graph2004} {pg : g.Projectable} (proj : g.project pg = .ofList xs) :
    ¬ Rdf2004.Consistent D multiple (· = g) := by
  simp only [clash,Bool.and_eq_true,List.any_eq_true,List.mem_filter,beq_iff_eq,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨s,q,u⟩,⟨left,du⟩,⟨func,data⟩,⟨t,k,w⟩,⟨right,dw⟩,⟨rfl,rfl⟩,diff⟩,_⟩ := ok
  cases u <;> cases w <;> try contradiction
  simp only [xml,different,beq_iff_eq,bne_iff_ne] at du dw diff
  have lhit := original proj left du
  have rhit := original proj right dw
  intro model
  obtain ⟨v,i,l,p,embed,sem,cover,a,sat⟩ := Rdf2004.consistent_singleton.mp model
  exact diff (sem.functional_xml
    (CardinalityInput.link proj sat (y := .iri owlDatatypeProperty) data)
    (CardinalityInput.link proj sat (y := .iri owlFunctionalProperty) func)
    (cover _ lhit).2.2 (cover _ rhit).2.2 (sat _ lhit).2 (sat _ rhit).2)

theorem clash_sound (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) (ok : clash xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  refine ⟨AliasProjection.exists_compatible (Bool.and_eq_true_iff.mp ok).2,?_⟩
  exact fun _ _ proj => inconsistent _ multiple ok proj

#print axioms clash_congr
#print axioms inconsistent
#print axioms clash_sound
end XmlFunctionCheck
end L4Factoidal.OWL.RdfBased
