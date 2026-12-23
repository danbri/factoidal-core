/-
OWL 2 RDF-Based Semantics (2012), Tables 5.3, 5.6 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A positive maximum holds for any subset of the values of a
functional property. An unqualified maximum of one on the universal
class also suffices to establish functionality. These implications
concern arbitrary interpretations, with no assumption that names
denote distinct resources or that the domain is finite.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables
import L4Factoidal.OWL.DirectImplications

namespace L4Factoidal.OWL.RdfBased.MaximumLaws
open L4Factoidal.RDF RL RestrictionTables

/-- At most one permits an empty set. -/
theorem one_iff {A : Type} (P : A → Prop) :
    Bound.maximum.holds 1 P ↔ ∀ a b, P a → P b → a = b := by
  constructor
  · exact fun bound _ _ => Direct.AtLeast.unique bound
  · rintro unique ⟨f,inj,all⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (inj 0 1 (unique _ _ (all 0) (all 1)))

/-- The qualifier may be arbitrary. It can exclude some or all
of the fillers, but cannot introduce a second distinct one. -/
theorem of_unique {A : Type} {P Q : A → Prop} {n : Nat} (positive : 1 ≤ n)
    (unique : ∀ a b, P a → P b → a = b) (sub : ∀ a, Q a → P a) :
    Bound.maximum.holds n Q := by
  intro many
  exact (one_iff P).mpr unique (many.weaken (Nat.succ_le_succ positive) sub)

section
variable {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
  {z q c x a b : i.idom} {n : Nat}

private theorem two_fillers {A : Type} {P : A → Prop} {u w : A}
    (limit : RestrictionTables.Bound.maximum.holds n P) (hu : P u) (hw : P w) :
    n ≠ 0 ∧ (n = 1 → u = w) := by
  constructor
  · rintro rfl
    exact limit ((RestrictionTables.minimum_one P).mpr ⟨u,hu⟩)
  · rintro rfl
    exact (one_iff P).mp limit u w hu hw

include h

theorem maximum (member : icext i x z) (onP : i.iext (i.iIri owlOnProperty) z q)
    (limit : i.iext (i.iIri owlMaxCardinality) z (p.numbers.value n))
    (left : i.iext q x a) (right : i.iext q x b) :
    n ≠ 0 ∧ (n = 1 → a = b) :=
  two_fillers ((h.restrictions.cardinality .maximum z n q limit onP x).mp member) left right

theorem qualified (member : icext i x z) (onP : i.iext (i.iIri owlOnProperty) z q)
    (limit : i.iext (i.iIri owlMaxQualifiedCardinality) z (p.numbers.value n))
    (onC : i.iext (i.iIri owlOnClass) z c)
    (left : i.iext q x a) (right : i.iext q x b) (ca : icext i a c) (cb : icext i b c) :
    n ≠ 0 ∧ (n = 1 → a = b) :=
  two_fillers ((h.restrictions.onClass .maximum z n q c limit onP onC x).mp member)
    ⟨left,ca⟩ ⟨right,cb⟩

/-- The property typing comes from the owl:onProperty edge. The
restriction must already be present. Existence of a describing
resource does not follow from functionality alone. -/
theorem functional_iff (onP : i.iext (i.iIri owlOnProperty) z q)
    (limit : i.iext (i.iIri owlMaxCardinality) z (p.numbers.value 1)) :
    icext i q (i.iIri owlFunctionalProperty) ↔ ∀ y, icext i y z := by
  have prop := (h.vocabulary.properties.onProperty.2 _ _ onP).2
  rw [h.properties.functional,and_iff_right prop]
  exact forall_congr' fun y =>
    ((h.restrictions.cardinality .maximum z 1 q limit onP y).trans (one_iff _)).symm

/-- Every resource satisfies a positive qualified maximum on a
functional property. The qualifying class can be empty. -/
theorem qualified_of_functional (functional : icext i q (i.iIri owlFunctionalProperty))
    (positive : 1 ≤ n) (onP : i.iext (i.iIri owlOnProperty) z q)
    (limit : i.iext (i.iIri owlMaxQualifiedCardinality) z (p.numbers.value n))
    (onC : i.iext (i.iIri owlOnClass) z c) (y : i.idom) : icext i y z :=
  (h.restrictions.onClass .maximum z n q c limit onP onC y).mpr
    (of_unique positive (((h.properties.functional q).mp functional).2 y) (fun _ h => h.1))

/-- In a restriction using owl:onDataRange, the property is a
datatype property. Table 5.1 ensures that all its objects are in LV.
For a positive bound, restricting them further always preserves
functionality. -/
theorem data_of_functional (functional : icext i q (i.iIri owlFunctionalProperty))
    (positive : 1 ≤ n) (onP : i.iext (i.iIri owlOnProperty) z q)
    (limit : i.iext (i.iIri owlMaxQualifiedCardinality) z (p.numbers.value n))
    (onD : i.iext (i.iIri VocabularyTables.owlOnDataRange) z c) (y : i.idom) : icext i y z :=
  ((h.restrictions.onData .maximum z n q c limit onP onD).2 y).mpr
    (of_unique positive (((h.properties.functional q).mp functional).2 y) (fun _ e => e.2.1))

/-- A range assertion ensures that the qualifier includes every
target. The reverse implication need not hold for a narrower class. -/
theorem functional_iff_class (onP : i.iext (i.iIri owlOnProperty) z q)
    (limit : i.iext (i.iIri owlMaxQualifiedCardinality) z (p.numbers.value 1))
    (onC : i.iext (i.iIri owlOnClass) z c) (range : i.iext (i.iIri rdfsRange) q c) :
    icext i q (i.iIri owlFunctionalProperty) ↔ ∀ y, icext i y z := by
  have ⟨prop,_,all⟩ := (h.relations.range q c).mp range
  refine ⟨fun f => qualified_of_functional h f (by decide) onP limit onC,?_⟩
  intro each
  refine (h.properties.functional q).mpr ⟨prop,?_⟩
  intro y a b ya yb
  exact (qualified h (each y) onP limit onC ya yb (all _ _ ya) (all _ _ yb)).2 rfl

/-- The data-range variant compares denotations, so two different
literal spellings of the same value cannot violate functionality. -/
theorem functional_iff_data (onP : i.iext (i.iIri owlOnProperty) z q)
    (limit : i.iext (i.iIri owlMaxQualifiedCardinality) z (p.numbers.value 1))
    (onD : i.iext (i.iIri VocabularyTables.owlOnDataRange) z c)
    (range : i.iext (i.iIri rdfsRange) q c) :
    icext i q (i.iIri owlFunctionalProperty) ↔ ∀ y, icext i y z := by
  have ⟨prop,_,all⟩ := (h.relations.range q c).mp range
  have ⟨data,bound⟩ := h.restrictions.onData .maximum z 1 q c limit onP onD
  have literal := (h.vocabulary.parts.dataProperty q data).2
  refine ⟨fun f => data_of_functional h f (by decide) onP limit onD,?_⟩
  intro each
  refine (h.properties.functional q).mpr ⟨prop,?_⟩
  intro y a b ya yb
  exact (one_iff _).mp ((bound y).mp (each y)) a b
    ⟨literal _ _ ya,ya,all _ _ ya⟩ ⟨literal _ _ yb,yb,all _ _ yb⟩

end

#print axioms data_of_functional
#print axioms functional_iff_class
#print axioms functional_iff_data
#print axioms one_iff
#print axioms of_unique
#print axioms maximum
#print axioms qualified
#print axioms functional_iff
#print axioms qualified_of_functional
end L4Factoidal.OWL.RdfBased.MaximumLaws
