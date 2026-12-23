/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5, Tables 5.2,
5.3, 5.6, 5.9 and the informative Table 8.4.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Comprehension_Conditions_for_Property_Restrictions

Section 8 warns of inconsistency. Two instances of Table 8.4 suffice.
The self row ranges over IP. The qualified maximum row with owl:onClass
ranges over INNI, IC and IP. Only the owl:onDataRange version narrows
the property to IODP. Neither instance needs the optional tuple rows.
-/
import L4Factoidal.OWL.RdfBased.ComprehensionScope
import L4Factoidal.OWL.RdfBased.IdentityBounds

namespace L4Factoidal.OWL.RdfBased.Comprehension
open L4Factoidal.RDF Spec2004 RL RestrictionTables

variable {i : RDF.Interp} {p : Parameters i} {truth : i.idom}

/-- Tables 5.6 and 5.9. At most zero identity successors belonging
to c means exactly nonmembership in c. The argument uses neither a
Boolean constructor nor a comprehension assumption. -/
theorem maximum_zero_identity (h : SemanticTables i p) {c z : i.idom}
    (bound : i.iext (i.iIri owlMaxQualifiedCardinality) z (p.numbers.value 0))
    (qualifier : i.iext (i.iIri owlOnClass) z c)
    (link : i.iext (i.iIri owlOnProperty) z (i.iIri owlSameAs)) (x : i.idom) :
    icext i x z ↔ ¬ icext i x c := by
  simpa [IdentityBounds.AtCount] using
    IdentityBounds.qualified h .maximum bound qualifier link x

/-- These five edges alone conflict with the normative tables.
The self restriction r contains exactly the resources that are
members of themselves. Substituting z yields z ∈ z iff z ∉ z. -/
theorem no_self_maximum_zero (h : SemanticTables i p) {r z : i.idom}
    (self : i.iext (i.iIri owlHasSelf) r truth)
    (onType : i.iext (i.iIri owlOnProperty) r (i.iIri rdfType))
    (bound : i.iext (i.iIri owlMaxQualifiedCardinality) z (p.numbers.value 0))
    (qualifier : i.iext (i.iIri owlOnClass) z r)
    (link : i.iext (i.iIri owlOnProperty) z (i.iIri owlSameAs)) : False := by
  have diagonal : icext i z r ↔ icext i z z := h.restrictions.hasSelf _ _ _ self onType z
  have conflict := diagonal.trans (maximum_zero_identity h bound qualifier link z)
  have outside : ¬ icext i z r := fun hx => conflict.mp hx hx
  exact outside (conflict.mpr outside)

variable {v : Vocabulary} {l : Assignment i} {A : Type} {D : Rdf2004.Specification A}
    {multiple : Bool} {embed : A → i.idom}

/-- RDF property typing supplies I(rdf:type) ∈ IP. Table 5.3 types
the self restriction, Table 5.2 places it in IC, and Table 5.3
also supplies I(owl:sameAs) ∈ IP. The self flag can in particular
be the prescribed interpretation of "true"^^xsd:boolean. -/
theorem restrictions_incompatible (sem : Rdf2004.Interpretation D multiple v l p embed)
    (extra : Restrictions i p.numbers truth) : False := by
  have prop : icext i (i.iIri rdfType) (i.iIri RDFS.rdfProperty) :=
    sem.rdf.properties _ _ _ (sem.tables.vocabulary.classes.thing.2 i.idomWit)
  obtain ⟨r,self,onType⟩ := extra.hasSelf _ prop
  have typed := (sem.tables.vocabulary.properties.onProperty.2 _ _ onType).1
  have cls := sem.tables.vocabulary.classes.restriction.2 _ typed
  obtain ⟨z,bound,qualifier,link⟩ := extra.onClass .maximum 0 r _ cls
    sem.tables.vocabulary.properties.sameAs.1
  exact no_self_maximum_zero sem.tables self onType bound qualifier link

variable {gs hs : Collection} {s : Assumptions}

/-- Selecting the single-property rows of Table 8.4 excludes all
models, independently of Tables 8.1–8.3 and 8.5–8.6. -/
theorem no_model_with_restrictions (rows : s .restrictions) :
    ¬ ConsistentWith s D multiple gs := by
  rintro ⟨v,i,l,p,e,sem,ext,_⟩
  have extra : RestrictionsAt v l p.numbers := ext .restrictions rows
  exact restrictions_incompatible sem extra.2

/-- Under this extra assumption even arbitrary conclusions follow.
This cannot establish a normative entailment or a conformance result. -/
theorem vacuous_with_restrictions (rows : s .restrictions) :
    EntailsWith s D multiple gs hs := by
  intro v i l p e sem ext sat
  exact (no_model_with_restrictions rows (D := D) (multiple := multiple) (gs := gs)
    ⟨v,i,l,p,e,sem,ext,sat⟩).elim

#print axioms maximum_zero_identity
#print axioms no_self_maximum_zero
#print axioms restrictions_incompatible
#print axioms no_model_with_restrictions
#print axioms vacuous_with_restrictions
end L4Factoidal.OWL.RdfBased.Comprehension
