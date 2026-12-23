/-
Controls for the boundary between OWL 2 RDF-Based Semantics §5
and the informative comprehension conditions of §§8.4–8.6.
-/
import L4Factoidal.OWL.RdfBased.ComprehensionRestrictions
import L4Factoidal.OWL.RdfBased.AliasJointData
import L4Factoidal.OWL.RdfBased.JointRestrictions

namespace L4Factoidal.OWL.RdfBased.Comprehension.Tests
open L4Factoidal.RDF Spec2004 RL VocabularyTables JointDatatypes DS

variable {o : Options} {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {multiple : Bool} {i : RDF.Interp} {v : Vocabulary} {l : Assignment i}
    {p : Parameters i} {embed : Domain o → i.idom}

/-- A graph accepted by the mixed model construction has a model
missing even the self row of Table 8.4, for every value of the flag.
This works for both choices of tuple support. -/
theorem without_self_row (pair : Model.Expanded.XmlPair o)
    (accept : Model.Expanded.IncludesVocabulary iri) (multiple : Bool)
    {xs : List Triple} {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (valid : g.Valid (rdf o iri tag r).syntaxRules) (ok : AliasJointData.check xs = true) :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p embed,
      Rdf2004.Satisfies (rdf o iri tag r) multiple v l p embed g ∧
      ∀ truth, ¬ SelfRow i truth := by
  obtain ⟨_,_,_,_,_,sat,missing⟩ := AliasJointData.witness (multiple := multiple)
    pair accept eq valid ok
  refine ⟨_,_,_,_,_,sat,?_⟩
  intro _ extra
  obtain ⟨z,q,link⟩ := onProperty_nonempty_of_self sat.1.tables extra
  exact missing z q link

/-- The missing self row also precludes the full bundle. The preceding
result identifies a specific failure in the constructed model. -/
theorem without_restrictions (pair : Model.Expanded.XmlPair o)
    (accept : Model.Expanded.IncludesVocabulary iri) (multiple : Bool)
    {xs : List Triple} {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (valid : g.Valid (rdf o iri tag r).syntaxRules) (ok : AliasJointData.check xs = true) :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p embed,
      Rdf2004.Satisfies (rdf o iri tag r) multiple v l p embed g ∧
      ∀ truth, ¬ Restrictions i p.numbers truth := by
  obtain ⟨v,i,l,p,e,sat,missing⟩ := without_self_row pair accept multiple eq valid ok
  exact ⟨v,i,l,p,e,sat,fun truth extra => missing truth extra.hasSelf⟩

private def lengthName : WfIri := ⟨"http://www.w3.org/2001/XMLSchema#length",rfl⟩

/-- Table 8.5 alone conflicts with the printed normative conditions
at this map. Use the admissible xsd:hexBinary length argument zero.
No use is made of Table 8.1 or a general list existence assumption. -/
theorem no_datatype_comprehension
    (sem : Rdf2004.Interpretation (rdf o iri tag r) multiple v l p embed) :
    ¬ DatatypeRestrictions i p.facets := by
  intro extra
  let t := Binary.Format.hex.iri
  have ht : t ∈ datatypeNames := (standard o _).mp ((binary o).name .hex)
  have hf : lengthName ∈ facetNames := by decide +kernel
  have ent := (entry o iri tag r (t := t) (d := DirectMap.meaning (direct o) t)).mpr ⟨ht,rfl⟩
  let x := p.numbers.value 0
  have hx : icext i x (i.iIri RDFS.rdfsLiteral) :=
    (sem.tables.vocabulary.datatype xsdNonNegativeInteger (by decide +kernel)).2 x
      ((p.numbers.extension x).mpr ⟨0,rfl⟩)
  have legal : p.facets.IFS (i.iIri t) (i.iIri lengthName) x := by
    refine ⟨lengthName,rfl,(sem.values.space _ _ ent _ _).mpr ⟨_,?_,(sem.values.numbers 0).symm⟩⟩
    exact ((binary o).arguments .hex lengthName _).mpr ⟨.inl rfl,0,rfl⟩
  obtain ⟨z,s,nodes,seq,base,decl,_⟩ := extra _ (sem.tables.vocabulary.datatypes t ht) 1
    (fun _ => i.iIri lengthName) (fun _ => x)
    (fun _ => sem.tables.vocabulary.facets lengthName hf) (fun _ => hx) (fun _ => legal)
  have empty := only_empty o iri tag r sem ht base decl seq
  simpa using congrArg List.length empty

#print axioms without_self_row
#print axioms without_restrictions
#print axioms no_datatype_comprehension
end L4Factoidal.OWL.RdfBased.Comprehension.Tests
