/-
Reconstruct the parameters of an OWL 2 RDF-Based interpretation,
Definitions 4.1–4.2, for a structure with no rdf:first edges.
The datatype map and the RDF reading are fixed throughout. Both
the numbers and the facets are determined on all required arguments.
-/
import L4Factoidal.OWL.RdfBased.Model.Carrier
import L4Factoidal.OWL.RdfBased.Model.FacetImage
import L4Factoidal.OWL.RdfBased.Model.EmptySequences

namespace L4Factoidal.OWL.RdfBased.Model
open L4Factoidal.RDF Spec2004 RL

variable {A : Type} {D : Rdf2004.Specification A} {P : Plain → Prop}
    {i : RDF.Interp} {p : Parameters i} {e : A → i.idom} {multiple : Bool}

/-- Conditions on the resource interpretation and one embedding.
The last two fields accommodate extra datatype and facet names.
No literal assignment, number map, tuple extension or facet functions
need to be supplied. -/
structure Basis (D : Rdf2004.Specification A) (P : Plain → Prop)
    (i : RDF.Interp) (e : A → i.idom) : Prop extends Ground D P i e where
  values : FacetImage.Values D i e
  compatible : FacetImage.Compatible D i e
  covers : DatatypeMaps.CoversFacets D.map
  facetNames : ∀ u d, D.map u = some d → ∀ f x, d.facet f x → D.syntaxRules.Reference f

namespace Basis

theorem of_carrier (h : Carrier D P multiple i p e) : Basis D P i e where
  toGround := h.toGround
  values := h.values.values
  compatible := FacetImage.Exact.compatible (F := p.facets) ⟨h.values.space,h.values.restrictions⟩
  covers := h.values.covers
  facetNames := h.values.facetsInVocabulary

/-- When the map has only the standard names, Definition 4.1
supplies both remaining facet obligations. -/
theorem standard (only : ∀ u d, D.map u = some d → u ∈ VocabularyTables.datatypeNames)
    (ground : Ground D P i e) (values : FacetImage.Values D i e)
    (compat : FacetImage.Compatible D i e) : Basis D P i e where
  toGround := ground
  values := values
  compatible := compat
  covers := DatatypeMaps.standard_covers D.standard only
  facetNames := by
    intro u d entry f x active
    have hu := only u d entry
    obtain ⟨k,hk,agree⟩ := D.standard u hu
    rw [entry] at hk
    cases hk
    exact ground.names.2.2 f (D.ref.facets u hu f x ((agree.2.2.1 f x).mp active))

theorem ground_faithful (h : Ground D P i e) : FacetImage.Faithful D i e := by
  intro u d w k x y hd hk hx hy eq
  obtain ⟨_,ha,va,_⟩ := D.meaning u d hd
  obtain ⟨_,hb,vb,_⟩ := D.meaning w k hk
  exact h.faithful _ _ (.inr ⟨_,_,ha,.inr ((va _).mpr hx)⟩)
    (.inr ⟨_,_,hb,.inr ((vb _).mpr hy)⟩) eq

private theorem natural_entry (D : Rdf2004.Specification A) :
    ∃ d, D.map xsdNonNegativeInteger = some d ∧
      ∀ x, d.value x ↔ ∃ n, D.ref.nat n = x := by
  obtain ⟨d,entry,agree⟩ := D.standard xsdNonNegativeInteger (by decide +kernel)
  exact ⟨d,entry,fun x => (agree.1 x).trans (D.ref.nonnegative x)⟩

def numbers (h : Basis D P i e) : NonnegativeValues i where
  value n := e (D.ref.nat n)
  distinct := by
    intro m n eq
    obtain ⟨d,entry,val⟩ := natural_entry D
    exact D.ref.injective m n (ground_faithful h.toGround _ _ _ _ _ _ entry entry
      ((val _).mpr ⟨m,rfl⟩) ((val _).mpr ⟨n,rfl⟩) eq)
  extension := by
    intro v
    obtain ⟨d,entry,val⟩ := natural_entry D
    rw [h.values _ _ entry]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨n,rfl⟩ := (val x).mp hx
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨_,(val _).mpr ⟨n,rfl⟩,rfl⟩

def parameters (h : Basis D P i e) (multiple : Bool) : Parameters i :=
  ⟨h.numbers,FacetImage.build h.values h.compatible,EmptySequences.tuples i multiple⟩

theorem realises (h : Basis D P i e) (multiple : Bool) :
    DatatypeMaps.RealisesValues D.ref D.map D.syntaxRules.Reference i (h.parameters multiple) e :=
  have exactF := FacetImage.exact_build h.values h.compatible
  ⟨h.covers,h.facetNames,ground_faithful h.toGround,h.values,fun _ => rfl,
   exactF.space,exactF.restrictions⟩

/-- The remaining OWL obligations are the table groups on the
resource relations. Table 5.7 still applies at the empty sequence. -/
structure Laws (h : Basis D P i e) (multiple : Bool) : Prop where
  empty : EmptySequences.Empty i
  vocabulary : VocabularyTables i multiple
  boolean : BooleanTables i
  restrictions : RestrictionTables i h.numbers
  atNil : EmptySequences.EmptyRestriction i
  relations : RelationTables i
  properties : PropertyTables i

theorem carrier (h : Basis D P i e) (laws : h.Laws multiple) :
    Carrier D P multiple i (h.parameters multiple) e where
  toGround := h.toGround
  values := h.realises multiple
  mode := EmptySequences.mode i multiple
  tables := {
    vocabulary := by
      change VocabularyTables i (EmptySequences.tuples i multiple).isSome
      rw [EmptySequences.mode]
      exact laws.vocabulary
    boolean := laws.boolean
    restrictions := laws.restrictions
    multiple := fun t _ => EmptySequences.onProperties laws.empty t
    facets := (EmptySequences.facet_iff laws.empty _).mpr laws.atNil
    relations := laws.relations
    properties := laws.properties
  }

private theorem equal_numbers {a b : NonnegativeValues i} (eq : a.value = b.value) : a = b := by
  cases a
  cases b
  cases eq
  rfl

private theorem numbers_eq (h : Carrier D P multiple i p e) :
    p.numbers = (of_carrier h).numbers := by
  have eq : p.numbers.value = (of_carrier h).numbers.value := funext h.values.numbers
  exact equal_numbers eq

theorem laws_of_carrier (h : Carrier D P multiple i p e) (empty : EmptySequences.Empty i) :
    (of_carrier h).Laws multiple where
  empty := empty
  vocabulary := h.mode ▸ h.tables.vocabulary
  boolean := h.tables.boolean
  restrictions := (numbers_eq h) ▸ h.tables.restrictions
  atNil := (EmptySequences.facet_iff empty _).mp h.tables.facets
  relations := h.tables.relations
  properties := h.tables.properties

#print axioms of_carrier
#print axioms standard
#print axioms numbers
#print axioms realises
#print axioms carrier
#print axioms laws_of_carrier
end Basis
end L4Factoidal.OWL.RdfBased.Model
