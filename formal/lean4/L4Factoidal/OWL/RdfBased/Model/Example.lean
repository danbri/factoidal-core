/-
An inhabited instance of the combined interpretation predicate.
The interpretation satisfies both readings of the RDF 2004
conditions, with and without the owl:onProperties extension.
The external meanings supplied by Toy.spec are examples only.
-/
import L4Factoidal.OWL.RdfBased.Model.Literals
import L4Factoidal.OWL.RdfBased.Model.Tables

namespace L4Factoidal.OWL.RdfBased.Model.Toy
open L4Factoidal.RDF Spec2004 RL VocabularyTables

theorem conditions (r : Reading) (multiple : Bool) :
    DConditions data (effective r) assignment realise where
  toRdfs := schema (tables multiple) (rdf r (tables multiple)) schemaNames
  expanded _ _ h := datatypeNames_in _ (entry.mp h).1
  faithful := faithful (v := effective r) (fun _ h => h)
  plainValue _ _ := rfl
  namesDatatype := by
    intro u d h
    obtain ⟨hu,rfl⟩ := entry.mp h
    exact name_std u hu
  extension := by
    intro u d h
    obtain ⟨hu,rfl⟩ := entry.mp h
    exact extension u hu
  valid := by
    rintro t ht x ⟨d,den,read⟩
    rw [denotes_key ht den] at read
    exact typed_read read
  invalid := by
    intro t ht d den bad
    rw [denotes_key ht den] at bad
    exact typed_invalid bad
  datatype u _ h := (tables multiple).vocabulary.datatypes u (entry.mp h).1

theorem interpretation (r : Reading) (multiple : Bool) :
    Rdf2004.Interpretation (spec absolute r) multiple (effective r)
      assignment (parameters multiple) realise where
  syntaxValid := effective_valid r
  names := required
  rdf := conditions r multiple
  coverage eq u _ h _ _ _ := .inl ⟨(entry.mp h).1,.inl eq⟩
  values := values _ _
  unrecognised := by
    intro t ht missing
    rcases ht with ⟨mem,_⟩ | eq
    · exact (missing ⟨_,(conditions r multiple).denotes (entry.mpr ⟨mem,rfl⟩)⟩).elim
    · apply typed_invalid
      rw [eq,show key owlThing = .other by decide +kernel]
      simp [lexical]
  mode := mode multiple
  tables := tables multiple

theorem empty_consistent (r : Reading) (multiple : Bool) :
    Rdf2004.Consistent (spec absolute r) multiple (fun _ => False) :=
  ⟨_,_,_,_,_,interpretation r multiple,fun _ h => h.elim⟩

#print axioms conditions
#print axioms interpretation
#print axioms empty_consistent
end L4Factoidal.OWL.RdfBased.Model.Toy
