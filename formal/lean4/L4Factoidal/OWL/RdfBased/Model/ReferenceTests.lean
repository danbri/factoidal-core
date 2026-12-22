/-
The example interpretation of OWL 2 RDF-Based Semantics §§4–5
under two different requirements on the datatype map. The toy map
has no active facets. A standard numeric entry separates the bound
properties even for the empty graph. Only this resource interpretation
is ruled out by the negative controls.
-/
import L4Factoidal.OWL.RdfBased.Model.Example
import L4Factoidal.OWL.RdfBased.Model.Basis
import L4Factoidal.OWL.RdfBased.Model.Completion
import L4Factoidal.OWL.RdfBased.DirectReference
import L4Factoidal.OWL.RdfBased.NumericFacetConsequences

namespace L4Factoidal.OWL.RdfBased.Model.Toy
open L4Factoidal.RDF Spec2004 DS.Numeric Struct.DL.DatatypeVocabulary

/-- Both names receive the model's default empty property. -/
theorem minimum_alias :
    model.iIri minInclusive = prop 24 ∧ model.iIri minExclusive = prop 24 := by
  change name minInclusive = prop 24 ∧ name minExclusive = prop 24
  decide +kernel

variable {A : Type} {N : DS.DatatypeMap A} {p : Parameters model}
    {m : DatatypeMaps.Map A} {iri : WfIri → Prop} {e : A → model.idom}

/-- Even one numeric entry suffices. The contradiction is independent
of the choice of embedding, facets, tuple setting and vocabulary. -/
theorem no_numeric_values {x : RealValue → A} (laws : Agrees N x)
    {ref : DatatypeMaps.Reference A} {t : WfIri} {d : DatatypeMaps.Datatype A}
    (family : RealFamily t.val) (entry : m t = some d) (agree : d.Agrees (DirectMap.meaning N t)) :
    ¬ DatatypeMaps.RealisesValues ref m iri model p e := by
  intro h
  have eq : model.iIri minInclusive = model.iIri minExclusive :=
    minimum_alias.1.trans minimum_alias.2.symm
  exact (by decide : minInclusive ≠ minExclusive)
    (NumericFacetConsequences.bounds_injective h entry agree laws family
      (by decide) (by decide) eq)

/-- Any admissible extension of a supplied source includes owl:real,
even though owl:real has no lexical forms. -/
theorem no_source_values (S : DirectReference.Source N)
    (admissible : DatatypeMaps.Admissible S.reference m) :
    ¬ DatatypeMaps.RealisesValues S.reference m iri model p e := by
  obtain ⟨d,entry,agree⟩ := admissible realIRI (by decide +kernel)
  exact no_numeric_values S.numeric (t := realIRI) (.inl rfl) entry agree

variable (S : DirectReference.Source N) (r : Reading)
    (xml : DS.XmlLiteral.Laws S.xmlSyntax (S.excluded r) N)

theorem no_source_interpretation {multiple : Bool} {v : Vocabulary} {l : Assignment model} :
    ¬ Rdf2004.Interpretation (DirectReference.spec S r xml) multiple v l p e :=
  fun h => no_source_values S (DirectReference.spec S r xml).standard h.values

/-- Reconstructing the facet parameters cannot repair the aliases. -/
theorem no_source_basis {P : Plain → Prop} :
    ¬ Basis (DirectReference.spec S r xml) P model e :=
  fun h => no_source_values S (DirectReference.spec S r xml).standard (h.realises false)

/-- Positive control on exactly the same resources, IRI assignment
and property extensions, with the explicit example meanings. -/
theorem basis_laws (r : Reading) (multiple : Bool) :
    ∃ b : Basis (spec absolute r) (effective r).plain model realise, b.Laws multiple := by
  have h := Carrier.extract (interpretation r multiple) (P := (effective r).plain)
    (fun _ mem => mem)
  exact ⟨Basis.of_carrier h,Basis.laws_of_carrier h no_link⟩

#print axioms minimum_alias
#print axioms no_numeric_values
#print axioms no_source_values
#print axioms no_source_interpretation
#print axioms no_source_basis
#print axioms basis_laws
end L4Factoidal.OWL.RdfBased.Model.Toy
