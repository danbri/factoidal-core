/-
Embed the joint OWL datatype map without identifying a datatype entity
with a literal value, or duplicating values shared across datatypes.
The extra anonymous classes indexed by IRIs outside the map have no
constraints from the map. Only the 33 assigned names use their classes.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Interpretation
import L4Factoidal.OWL.RdfBased.Model.TwoValues
import L4Factoidal.OWL.RdfBased.Model.Standard
import L4Factoidal.OWL.RdfBased.JointRestrictions

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
open L4Factoidal.RDF Spec2004 Assembly JointDatatypes

def XmlPair (o : Options) := ∃ s t, o.xml.lexical s ∧ o.xml.lexical t ∧ s ≠ t

variable (o : Options) (pair : XmlPair o)

noncomputable def family : Family where
  A := Domain o
  space u x := (direct o).names u → (direct o).space u x
  two := by
    intro u
    by_cases hu : (direct o).names u
    · obtain ⟨x,y,hx,hy,ne⟩ := two_values o pair u hu
      exact ⟨x,y,fun _ => hx,fun _ => hy,ne⟩
    · exact ⟨Input.code o.xml RDFS.rdfType,Input.code o.xml RDFS.rdfProperty,
        fun h => (hu h).elim,fun h => (hu h).elim,
        fun h => (by decide +kernel : RDFS.rdfType ≠ RDFS.rdfProperty)
          (Sum.inr.inj (Sum.inl.inj h))⟩

/-- Only the reserved IRI summand denotes datatype entities. -/
def realise : Domain o → U (family o pair)
  | .inl (.inr u) => .dt u
  | x => .value x

theorem injective (x y : Domain o) (e : realise o pair x = realise o pair y) : x = y := by
  rcases x with (x|x)|x <;> rcases y with (y|y)|y <;> cases e <;> rfl

theorem value {u : WfIri} {x : Domain o} (hx : (direct o).space u x) :
    realise o pair x = .value x := by
  rcases x with (x|t)|x
  · rfl
  · exact (JointDatatypes.outside o u t hx).elim
  · rfl

variable (lit : WfLiteral → U (family o pair))

theorem values (u : WfIri) (hu : (direct o).names u) (y : U (family o pair)) :
    icext (model _ lit) y (name u) ↔
      FacetImage.Image (realise o pair) ((direct o).space u) y := by
  rw [icext_iff,name_datatype ((standard o u).mp hu)]
  constructor
  · rintro ⟨a,rfl,ha⟩
    exact ⟨a,ha hu,value o pair (ha hu)⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,value o pair ha,fun _ => ha⟩

theorem facet_coherence (iri : WfIri → Prop) (tags : String → Prop) :
    Standard.Coherent (direct o) (model _ lit) := by
  apply Standard.separate (source o iri tags)
  intro f g hf hg e
  change name (M := family o pair) f = name g at e
  rw [name_facet hf,name_facet hg] at e
  exact U.facet.inj e

#print axioms family
#print axioms injective
#print axioms values
#print axioms facet_coherence
end L4Factoidal.OWL.RdfBased.Model.Expanded
