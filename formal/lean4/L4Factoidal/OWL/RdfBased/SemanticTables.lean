/-
OWL 2 RDF-Based Semantics, 11 December 2012, §5, Tables 5.1–5.15.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

These are the extra conditions in Definition 4.2. The surrounding
D-interpretation with facets, its vocabulary and its datatype map
remain separate obligations. Comprehension conditions from the
informative correspondence discussion are not imposed here.
-/
import L4Factoidal.OWL.RdfBased.VocabularyTables
import L4Factoidal.OWL.RdfBased.BooleanTables
import L4Factoidal.OWL.RdfBased.FacetTable
import L4Factoidal.OWL.RdfBased.SharedRestriction

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF RL

/-- Parameters taken from the same interpretation. The option records
the choice to include the additional owl:onProperties conditions in
both §5.3 and §5.6. Absence imposes no such conditions. -/
structure Parameters (i : RDF.Interp) where
  numbers : NonnegativeValues i
  facets : Facets i
  tuples : Option (RestrictionTables.TupleExtension i)

structure SemanticTables (i : RDF.Interp) (p : Parameters i) : Prop where
  vocabulary : VocabularyTables i p.tuples.isSome
  boolean : BooleanTables i
  restrictions : RestrictionTables i p.numbers
  multiple : ∀ t, p.tuples = some t → RestrictionTables.OnProperties i t
  facets : FacetTable i p.facets
  relations : RelationTables i
  properties : PropertyTables i

namespace SemanticTables
variable {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)

include h

theorem pilot : PilotTableConditions i :=
  ⟨h.relations.domain,h.relations.range,h.properties.symmetric,h.relations.sameAs,h.boolean.oneOf⟩

theorem shared : SharedRestrictionConditions i :=
  ⟨h.properties,h.relations,p.numbers,h.restrictions⟩

theorem union_condition : CondUnionOf i :=
  h.boolean.condUnionOf fun a b ha hb sub => (h.relations.subClassOf a b).mpr ⟨ha,hb,sub⟩

theorem complement_condition : CondComplementOfDisjoint i :=
  h.boolean.condComplementOfDisjoint fun a b ha hb apart =>
    (h.relations.disjointWith a b).mpr ⟨ha,hb,fun x hx hy => apart x ⟨hx,hy⟩⟩

theorem forget_tuples : SemanticTables i {p with tuples := none} where
  vocabulary := { h.vocabulary with onPropertiesTyping := by simp }
  boolean := h.boolean
  restrictions := h.restrictions
  multiple := by simp
  facets := h.facets
  relations := h.relations
  properties := h.properties

omit h in
theorem with_tuples_iff (t : RestrictionTables.TupleExtension i) :
    SemanticTables i {p with tuples := some t} ↔
      SemanticTables i {p with tuples := none} ∧ VocabularyTables i true ∧
        RestrictionTables.OnProperties i t := by
  constructor
  · exact fun ht => ⟨ht.forget_tuples,ht.vocabulary,ht.multiple t rfl⟩
  · rintro ⟨plain,typed,ext⟩
    refine ⟨typed,plain.boolean,plain.restrictions,?_,plain.facets,plain.relations,plain.properties⟩
    intro u eq
    cases eq
    exact ext

end SemanticTables

/-- Restrict interpretations admitted by an independently specified
D-interpretation requirement. The requirement relates the parameters
to the *given* datatype map and vocabulary. This keeps the same map
fixed across all models of the premise and conclusion. -/
def UnderTables (base : (i : RDF.Interp) → Parameters i → Prop) (i : RDF.Interp) : Prop :=
  ∃ p, base i p ∧ SemanticTables i p

theorem pilot_under_tables {g h : GraphDen} (base : (i : RDF.Interp) → Parameters i → Prop)
    (ent : PilotEntails g h) : GraphDen.EntailsUnder (UnderTables base) g h := by
  rintro i ⟨p,_,tables⟩
  exact ent.under_tables i tables.pilot

theorem shared_under_tables {g h : GraphDen} (base : (i : RDF.Interp) → Parameters i → Prop)
    (ent : GraphDen.EntailsUnder SharedRestrictionConditions g h) :
    GraphDen.EntailsUnder (UnderTables base) g h := by
  rintro i ⟨p,_,tables⟩
  exact ent i tables.shared

#print axioms SemanticTables.pilot
#print axioms SemanticTables.shared
#print axioms SemanticTables.union_condition
#print axioms SemanticTables.complement_condition
#print axioms SemanticTables.with_tuples_iff
#print axioms pilot_under_tables
#print axioms shared_under_tables
end L4Factoidal.OWL.RdfBased
