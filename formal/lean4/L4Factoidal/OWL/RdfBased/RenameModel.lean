/-
A model construction for OWL 2 RDF-Based Semantics §4.2. Any map of
IRI names respecting the vocabulary, datatype and facet conditions
of Rename, with an optional empty denotation for rdf:first, gives a new interpretation, with the same resource domain
and relation extensions. The vocabulary and the interpretation of
names outside the fixed set can change simultaneously.
-/
import L4Factoidal.OWL.RdfBased.RenameRdf
import L4Factoidal.OWL.RdfBased.RenameFacets
import L4Factoidal.OWL.RdfBased.RenameTables

namespace L4Factoidal.OWL.RdfBased.Rename
open L4Factoidal.RDF Spec2004

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool} {v : Vocabulary}
    {i : RDF.Interp} {l : Assignment i} {p : Parameters i} {embed : A → i.idom}
    {f : Change}

theorem interpretation (h : Rdf2004.Interpretation D multiple v l p embed)
    (fix : Fixes D f) (ok : Stable p f) (fac : FixesFacets D f) :
    Rdf2004.Interpretation D multiple (vocab D v) (assign l f) (params ok) embed where
  syntaxValid := ⟨fun _ valid => valid,h.syntaxValid.2.1,fun t ht => h.syntaxValid.2.2 t ht.1⟩
  names := h.names.mono h.syntaxValid.1
  rdf := rdf h fix
  coverage corrected u d entry s x read := ⟨h.coverage corrected u d entry s x read,d,entry⟩
  values := values h fix ok fac
  unrecognised := by
    intro t ht missing
    obtain ⟨d,entry⟩ := ht.2
    exact (missing ⟨d,(rdf h fix).denotes entry⟩).elim
  mode := by
    change (p.tuples.map (tuple f)).isSome = multiple
    rw [Option.isSome_map,h.mode]
  tables := tables h.tables ok (facets h.tables.facets h.tables.vocabulary.properties.bottomObjectProperty.2 ok)

#print axioms interpretation
end L4Factoidal.OWL.RdfBased.Rename
