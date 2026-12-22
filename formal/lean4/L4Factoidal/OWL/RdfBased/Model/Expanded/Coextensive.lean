/-
OWL 2 RDF-Based Semantics (Second Edition), Table 5.9
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A witness to the distinction between equality of extensions and
equality of resources. In this model, classes indexed by names outside
the joint datatype map can share the extension of all literal values.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Values

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
open L4Factoidal.RDF

variable {o : JointDatatypes.Options} {pair : XmlPair o}
  (lit : WfLiteral → U (family o pair)) {u v : WfIri}

theorem alias_class (hu : classAlias u = true) :
    icext (model (family o pair) lit) (name u) ((model (family o pair) lit).iIri RDFS.rdfsClass) := by
  rw [name_classAlias hu]
  exact (ic lit _).mpr (.inr ⟨_,rfl⟩)

theorem alias_distinct (M : Family) (hu : classAlias u = true) (hv : classAlias v = true)
    (ne : u ≠ v) : name (M := M) u ≠ name v := by
  rw [name_classAlias hu,name_classAlias hv]
  exact fun h => ne (U.dt.inj h)

private theorem extension (hu : classAlias u = true) (x : U (family o pair)) :
    icext (model (family o pair) lit) x (name u) ↔ ∃ a, x = .value a := by
  have outside : ¬ (JointDatatypes.direct o).names u := by
    intro inside
    have standard : VocabularyTables.datatypeNames.all (fun t => !classAlias t) = true := by
      decide +kernel
    have no := List.all_eq_true.mp standard u ((JointDatatypes.standard o u).mp inside)
    simp [hu] at no
  rw [name_classAlias hu,icext_iff]
  exact ⟨fun ⟨a,eq,_⟩ => ⟨a,eq⟩,fun ⟨a,eq⟩ => ⟨a,eq,fun h => (outside h).elim⟩⟩

theorem coextensive (hu : classAlias u = true) (hv : classAlias v = true)
    (x : U (family o pair)) :
    icext (model (family o pair) lit) x (name u) ↔
    icext (model (family o pair) lit) x (name v) :=
  (extension lit hu x).trans (extension lit hv x).symm

#print axioms alias_class
#print axioms alias_distinct
#print axioms coextensive
end L4Factoidal.OWL.RdfBased.Model.Expanded
