import L4Factoidal.OWL.RdfBased.SemanticTables

/-! Connections across the table groups and boundary cases for
restrictions. All quantifiers range over the same RDF interpretation. -/
namespace L4Factoidal.OWL.RdfBased.SemanticTablesTests
open L4Factoidal.RDF RL RestrictionTables

variable {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    {z c r s v x : i.idom}

include h in
theorem some_iff_qualified_one
    (onR : i.iext (i.iIri owlOnProperty) z r)
    (someC : i.iext (i.iIri owlSomeValuesFrom) z c)
    (onR' : i.iext (i.iIri owlOnProperty) s r)
    (cls : i.iext (i.iIri owlOnClass) s c)
    (one : i.iext (i.iIri owlMinQualifiedCardinality) s (p.numbers.value 1)) :
    icext i x z ↔ icext i x s := by
  rw [h.restrictions.someValues z c r someC onR,
    h.restrictions.onClass .minimum s 1 r c one onR' cls, minimum_one]

include h in
theorem data_zero (onR : i.iext (i.iIri owlOnProperty) z r)
    (onD : i.iext (i.iIri VocabularyTables.owlOnDataRange) z c)
    (zero : i.iext (i.iIri owlQualifiedCardinality) z (p.numbers.value 0)) :
    icext i r (i.iIri owlDatatypeProperty) ∧
      (icext i x z ↔ ¬ ∃ y, i.iext r x y ∧ icext i y c) := by
  obtain ⟨typed,ext⟩ := h.restrictions.onData .exactly z 0 r c zero onR onD
  have literal := (h.vocabulary.parts.dataProperty r typed).2
  refine ⟨typed, (ext x).trans ((exactly_zero _).trans (not_congr ?_))⟩
  exact exists_congr fun y => and_iff_right_of_imp fun hy => literal x y hy.1

include h in
theorem self_any_value (onR : i.iext (i.iIri owlOnProperty) z r)
    (edge : i.iext (i.iIri owlHasSelf) z v) :
    icext i z (i.iIri owlRestriction) ∧ (icext i x z ↔ i.iext r x x) :=
  ⟨(h.vocabulary.properties.hasSelf.2 z v edge).1, h.restrictions.hasSelf z v r edge onR x⟩

include h in
theorem single_position {t : TupleExtension i} (enabled : p.tuples = some t)
    (seq : SeqIs i s [r]) (onPs : i.iext (i.iIri VocabularyTables.owlOnProperties) z s)
    (someC : i.iext (i.iIri owlSomeValuesFrom) z c) :
    icext i x z ↔ ∃ y, i.iext r x y ∧ icext i y c := by
  have ext := ((h.multiple t enabled).someValues z c s [r] seq (by simp) someC onPs).2 x
  rw [ext]
  constructor
  · rintro ⟨ys,edges,mem⟩
    exact ⟨ys 0,edges 0,(t.unary c ys).mp mem⟩
  · rintro ⟨y,edge,mem⟩
    refine ⟨fun _ => y,?_,(t.unary c (fun _ => y)).mpr mem⟩
    intro j
    have eq : j = 0 := by apply Fin.ext; have := j.isLt; simp at *
    rw [eq]
    exact edge

include h in
theorem unmodified_datatype (base : i.iext (i.iIri VocabularyTables.owlOnDatatype) z c)
    (empty : i.iext (i.iIri VocabularyTables.owlWithRestrictions) z (i.iIri rdfNil)) :
    i.iext (i.iIri owlEquivalentClass) z c := by
  obtain ⟨tz,tc⟩ := h.vocabulary.properties.onDatatype.2 z c base
  exact (h.relations.equivalentClass z c).mpr
    ⟨(h.vocabulary.parts.datatype z tz).1, (h.vocabulary.parts.datatype c tc).1,
     h.facets.empty base empty rfl⟩

-- The two positions in a repeated property sequence remain distinct.
example (u w : i.idom) (hu : i.iext r x u) (hw : i.iext r x w) :
    Fills i [r,r] x (fun j => if j.val = 0 then u else w) := by
  intro j
  have cases' : j = 0 ∨ j = 1 := (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j
  rcases cases' with rfl | rfl
  · exact hu
  · exact hw

#print axioms some_iff_qualified_one
#print axioms data_zero
#print axioms single_position
#print axioms unmodified_datatype
end L4Factoidal.OWL.RdfBased.SemanticTablesTests
