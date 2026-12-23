/-
All nonnegative integers from the shared datatype map can appear as
bounds in the universal-property model. This includes numerals larger
than the finite table of distinguished domain elements.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumNumbers

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
open L4Factoidal.RDF Spec2004 RL JointDatatypes

variable (o : Options) (pair : XmlPair o)

noncomputable def numbers : MaximumRole.Numbers (family o pair) :=
  { MaximumRole.numbers o pair with layout := .minimum }

noncomputable def exactNumbers : MaximumRole.Numbers (family o pair) :=
  { MaximumRole.numbers o pair with layout := .exactCount }

theorem exactEdge (iri : WfIri → Prop) (tags : String → Prop) (r : Reading) (k : Nat) :
    MaximumRole.extension (exactNumbers o pair) (prop 17) (cls 5)
      (realise o pair ((rdf o iri tags r).ref.nat k)) := by
  rw [MaximumRole.selected]
  refine ⟨rfl,_,value o pair (MaximumRole.natural_mem o k),?_⟩
  exact fun _ => MaximumRole.natural_mem o k

theorem minimum (iri : WfIri → Prop) (tags : String → Prop) (r : Reading) (k : Nat) :
    MaximumRole.extension (numbers o pair) (prop 17) (cls 4)
      (realise o pair ((rdf o iri tags r).ref.nat k)) := by
  rw [MaximumRole.selected]
  refine ⟨rfl,_,value o pair (MaximumRole.natural_mem o k),?_⟩
  exact fun _ => MaximumRole.natural_mem o k

#print axioms exactEdge
#print axioms minimum
end L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumRole
