/-
Controls for the single-property restriction rows of OWL 2 RDF-Based
Semantics (2012), Tables 5.6, 5.9 and 8.4.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The inhabited example uses a toy datatype specification. It exercises
the logical boundary in both tuple modes and supplies no suite result.
-/
import L4Factoidal.OWL.RdfBased.RestrictionComprehension
import L4Factoidal.OWL.RdfBased.Model.Example

namespace L4Factoidal.OWL.RdfBased.Comprehension.RestrictionTests
open L4Factoidal.RDF Spec2004 RL RestrictionTables Model

variable {i : RDF.Interp} {p : Parameters i} {v : Vocabulary} {l : Assignment i}
    {multiple : Bool} {A : Type} {D : Rdf2004.Specification A} {e : A → i.idom}

/-- With an unqualified maximum of zero on identity the class is
empty. The class parameter in `maximum_zero_identity` is essential. -/
theorem unqualified_zero (h : SemanticTables i p) {z : i.idom}
    (bound : i.iext (i.iIri owlMaxCardinality) z (p.numbers.value 0))
    (link : i.iext (i.iIri owlOnProperty) z (i.iIri owlSameAs)) (x : i.idom) :
    ¬ icext i x z := by
  intro mem
  exact (by decide : ¬ 1 ≤ 0) ((IdentityBounds.unqualified h .maximum bound link x).mp mem)

/-- Without a qualifier, every one of the three bounds at one
describes the universal class. -/
theorem unqualified_one (h : SemanticTables i p) {z : i.idom} (k : Bound)
    (bound : i.iext (i.iIri k.predicate) z (p.numbers.value 1))
    (link : i.iext (i.iIri owlOnProperty) z (i.iIri owlSameAs)) (x : i.idom) :
    icext i x z := by
  apply (IdentityBounds.unqualified h k bound link x).mpr
  cases k <;> simp [IdentityBounds.AtCount]

/-- Exact one on the identity relation recovers the qualifier. -/
theorem qualified_one (h : SemanticTables i p) {z c : i.idom}
    (bound : i.iext (i.iIri owlQualifiedCardinality) z (p.numbers.value 1))
    (qualifier : i.iext (i.iIri owlOnClass) z c)
    (link : i.iext (i.iIri owlOnProperty) z (i.iIri owlSameAs)) (x : i.idom) :
    icext i x z ↔ icext i x c := by
  simpa [IdentityBounds.AtCount] using IdentityBounds.qualified h .exactly bound qualifier link x

/-- Even a qualifier containing every resource cannot give two
distinct identity successors. -/
theorem qualified_two (h : SemanticTables i p) {z c : i.idom}
    (bound : i.iext (i.iIri owlMinQualifiedCardinality) z (p.numbers.value 2))
    (qualifier : i.iext (i.iIri owlOnClass) z c)
    (link : i.iext (i.iIri owlOnProperty) z (i.iIri owlSameAs)) (x : i.idom) :
    ¬ icext i x z := by
  simpa [IdentityBounds.AtCount] using IdentityBounds.qualified h .minimum bound qualifier link x

/-- The self selector accounts for the typed literal and gives the
diagonal class. This implication makes no model existence claim. -/
theorem self_selector (sem : Rdf2004.Interpretation D multiple v l p e)
    (rows : Meets (· = .selfRestrictions) v l p) :
    v.typed ⟨"true",xsdBoolean⟩ ∧ ∃ r,
      i.iext (i.iIri owlHasSelf) r (l.typed ⟨"true",xsdBoolean⟩) ∧
      ∀ x, icext i x r ↔ icext i x x := by
  have ext := rows .selfRestrictions rfl
  have prop : icext i (i.iIri rdfType) (i.iIri RDFS.rdfProperty) :=
    sem.rdf.properties _ _ _ (sem.tables.vocabulary.classes.thing.2 i.idomWit)
  obtain ⟨r,self,link⟩ := ext.2 _ prop
  exact ⟨ext.1,r,self,sem.tables.restrictions.hasSelf _ _ _ self link⟩

/-- An explicit model of the normative tables can lack each of
the individual comprehension rows used by the witness lemmas. -/
theorem missing_rows (multiple : Bool) :
    ¬ SomeValuesRow model ∧ (∀ t, ¬ SelfRow model t) ∧
    ∀ b, ¬ CardinalityRow model numbers b := by
  have h := tables multiple
  have prop := h.vocabulary.properties.sameAs.1
  have empty : ∀ x y, ¬ model.iext (model.iIri owlOnProperty) x y := no_link
  refine ⟨?_,?_,?_⟩
  · intro row
    obtain ⟨_,_,link⟩ := row _ _ h.vocabulary.classes.thing.1 prop
    exact empty _ _ link
  · intro t row
    obtain ⟨_,_,link⟩ := row _ prop
    exact empty _ _ link
  · intro b row
    obtain ⟨_,_,link⟩ := row 0 _ prop
    exact empty _ _ link

theorem empty_control (r : Reading) (multiple : Bool) :
    ConsistentWith (fun _ => False) (Toy.spec Toy.absolute r) multiple (fun _ => False) ∧
    (¬ ConsistentWith (· = .restrictions) (Toy.spec Toy.absolute r) multiple (fun _ => False)) ∧
    ¬ ConsistentWith (fun k => k = .selfRestrictions ∨ k = .booleans)
      (Toy.spec Toy.absolute r) multiple (fun _ => False) :=
  ⟨consistent_without.mpr (Toy.empty_consistent r multiple),no_model_with_restrictions rfl,
   no_model_self (.inr rfl) (.inl rfl)⟩

private def impossible : Graph2004 := (· = ⟨.iri owlThing,rdfType,.iri owlNothing⟩)

/-- The empty collection under the extra bundle entails even an
instance of owl:Nothing. A normative interpretation refutes it. -/
theorem impossible_conclusion (r : Reading) (multiple : Bool) :
    EntailsWith (· = .restrictions) (Toy.spec Toy.absolute r) multiple
      (fun _ => False) (· = impossible) ∧
    ¬ Rdf2004.Entails (Toy.spec Toy.absolute r) multiple (fun _ => False) (· = impossible) := by
  refine ⟨vacuous_with_restrictions rfl,?_⟩
  intro ent
  have sem := Toy.interpretation r multiple
  obtain ⟨_,_,sat⟩ := ent _ _ _ _ _ sem (fun _ h => h.elim) _ rfl
  exact sem.tables.vocabulary.classes.nothing.2 _ (sat _ rfl).2

#print axioms unqualified_zero
#print axioms unqualified_one
#print axioms qualified_one
#print axioms qualified_two
#print axioms self_selector
#print axioms missing_rows
#print axioms empty_control
#print axioms impossible_conclusion
end L4Factoidal.OWL.RdfBased.Comprehension.RestrictionTests
