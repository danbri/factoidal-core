/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.5 and §8.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The additional assumptions of the informative appendix can be studied
separately. They are not conformance modes. The introduction of §8
warns of inconsistency. Two existence assertions already suffice.
-/
import L4Factoidal.OWL.RdfBased.ComprehensionRestrictions
import L4Factoidal.OWL.RdfBased.Rdf2004
import L4Factoidal.OWL.RdfBased.PropertyConsequences

namespace L4Factoidal.OWL.RdfBased.Comprehension
open L4Factoidal.RDF Spec2004 RL

variable {i : RDF.Interp} {p : Parameters i} {v : Vocabulary} {l : Assignment i}
  {A : Type} {D : Rdf2004.Specification A} {multiple : Bool} {embed : A → i.idom}

/-- A single instance of the self row of Table 8.4 and the complement
row of Table 8.2 suffice. The property membership follows from RDF
semantics, since owl:Thing contains a resource and rdf:type relates
that resource to owl:Thing. The value of the self flag is immaterial. -/
theorem incompatible_self (sem : Rdf2004.Interpretation D multiple v l p embed)
    (booleans : Booleans i) {truth : i.idom} (row : SelfRow i truth) : False := by
  have prop : icext i (i.iIri rdfType) (i.iIri RDFS.rdfProperty) :=
    sem.rdf.properties _ _ _ (sem.tables.vocabulary.classes.thing.2 i.idomWit)
  obtain ⟨r,self,onP⟩ := row _ prop
  have typed := (sem.tables.vocabulary.properties.onProperty.2 _ _ onP).1
  have cls := sem.tables.vocabulary.classes.restriction.2 _ typed
  obtain ⟨c,comp⟩ := booleans.complementOf r cls
  exact PropertyConsequences.no_self_complement sem.tables self onP comp

/-- The original two-bundle result follows already from the self row
and Boolean comprehension. RestrictionComprehension gives a second
contradiction within the restriction bundle alone. -/
theorem incompatible (sem : Rdf2004.Interpretation D multiple v l p embed)
    (booleans : Booleans i) {truth : i.idom}
    (restrictions : Restrictions i p.numbers truth) : False :=
  incompatible_self sem booleans restrictions.hasSelf

/-- Tables 8.1–8.6. The final three choices allow individual parts of
Table 8.4 to be studied without its inconsistent single-property bundle
(`.restrictions`). Selecting an existence assumption does not itself
select a tuple interpretation. -/
inductive Clause
  | sequences | booleans | enumerations | restrictions
  | multipleRestrictions | datatypeRestrictions | inverses
  | someValues | selfRestrictions | unqualifiedCardinalities
  deriving DecidableEq

def Clause.holds (v : Vocabulary) (l : Assignment i) (p : Parameters i) : Clause → Prop
  | .sequences => Sequences i
  | .booleans => Booleans i
  | .enumerations => Enumerations i
  | .restrictions => RestrictionsAt v l p.numbers
  | .multipleRestrictions => MultipleRestrictions i
  | .datatypeRestrictions => DatatypeRestrictions i p.facets
  | .inverses => Inverses i
  | .someValues => SomeValuesRow i
  | .selfRestrictions =>
    v.typed ⟨"true",xsdBoolean⟩ ∧ SelfRow i (l.typed ⟨"true",xsdBoolean⟩)
  | .unqualifiedCardinalities => UnqualifiedCardinalities i p.numbers

abbrev Assumptions := Clause → Prop

def Meets (extra : Assumptions) (v : Vocabulary) (l : Assignment i) (p : Parameters i) : Prop :=
  ∀ c, extra c → c.holds v l p

/-- Both judgments restrict the same class of interpretations, with
one vocabulary and independent blank-node assignments per graph. -/
def ConsistentWith (extra : Assumptions) (D : Rdf2004.Specification A)
    (multiple : Bool) (gs : Collection) : Prop :=
  ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p embed,
    Rdf2004.Interpretation D multiple v l p embed ∧ Meets extra v l p ∧
    ∀ g, gs g → Spec2004.Satisfies v l g

def EntailsWith (extra : Assumptions) (D : Rdf2004.Specification A)
    (multiple : Bool) (gs hs : Collection) : Prop :=
  ∀ v (i : RDF.Interp) (l : Assignment i) p embed,
    Rdf2004.Interpretation D multiple v l p embed → Meets extra v l p →
    (∀ g, gs g → Spec2004.Satisfies v l g) → ∀ h, hs h → Spec2004.Satisfies v l h

variable {gs hs : Collection} {s t : Assumptions}

theorem consistent_without :
    ConsistentWith (fun _ => False) D multiple gs ↔ Rdf2004.Consistent D multiple gs := by
  simp [ConsistentWith,Meets,Rdf2004.Consistent]

theorem entails_without :
    EntailsWith (fun _ => False) D multiple gs hs ↔ Rdf2004.Entails D multiple gs hs := by
  simp [EntailsWith,Meets,Rdf2004.Entails]

theorem ConsistentWith.weaken (ok : ConsistentWith t D multiple gs)
    (sub : ∀ c, s c → t c) : ConsistentWith s D multiple gs := by
  obtain ⟨v,i,l,p,e,sem,ext,sat⟩ := ok
  exact ⟨v,i,l,p,e,sem,fun c h => ext c (sub c h),sat⟩

theorem EntailsWith.strengthen (ok : EntailsWith s D multiple gs hs)
    (sub : ∀ c, s c → t c) : EntailsWith t D multiple gs hs :=
  fun v i l p e sem ext => ok v i l p e sem (fun c h => ext c (sub c h))

/-- Boolean comprehension is incompatible with the self row alone,
independently of all cardinality comprehension conditions. -/
theorem no_model_self (b : s .booleans) (r : s .selfRestrictions) :
    ¬ ConsistentWith s D multiple gs := by
  rintro ⟨v,i,l,p,e,sem,ext,_⟩
  exact incompatible_self sem (ext .booleans b) (ext .selfRestrictions r).2

/-- This excludes even a model of the empty graph collection. -/
theorem no_model (b : s .booleans) (r : s .restrictions) :
    ¬ ConsistentWith s D multiple gs := by
  rintro ⟨v,i,l,p,e,sem,ext,_⟩
  have restrictions : RestrictionsAt v l p.numbers := ext .restrictions r
  exact incompatible sem (ext .booleans b) restrictions.2

/-- In particular a positive entailment test under both assumptions
is vacuous, regardless of the premise and conclusion. -/
theorem vacuous (b : s .booleans) (r : s .restrictions) : EntailsWith s D multiple gs hs := by
  intro v i l p e sem ext sat
  exact (no_model b r (D := D) (multiple := multiple) (gs := gs)
    ⟨v,i,l,p,e,sem,ext,sat⟩).elim

#print axioms incompatible_self
#print axioms incompatible
#print axioms consistent_without
#print axioms entails_without
#print axioms ConsistentWith.weaken
#print axioms EntailsWith.strengthen
#print axioms no_model_self
#print axioms no_model
#print axioms vacuous

end L4Factoidal.OWL.RdfBased.Comprehension
