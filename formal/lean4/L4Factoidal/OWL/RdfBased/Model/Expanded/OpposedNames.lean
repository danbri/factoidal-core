/-
OWL 2 RDF-Based Semantics (2012), Tables 5.2 and 5.3.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The denotations below are choices for one model with two classes of
restrictions on the same property. RDF and RDFS vocabulary, datatype
names and facets retain the denotations from the collection model.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListVocabulary

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
open L4Factoidal.RDF Spec2004 RL VocabularyTables

variable {M : Family}

private def choice (u : WfIri) : Option Point :=
  if u.val.toByteArray.data.toList[21]? != some 50 then none else
  if u == owlRestriction then some (cc 0) else
  if u == owlOnProperty then some (pp 15) else
  if u == owlMinCardinality then some (pp 17) else
  if u == owlMaxCardinality then some (pp 34) else
  if u == owlSomeValuesFrom then some (pp 33) else
  if u == owlAllValuesFrom then some (pp 32) else none

def denote (u : WfIri) : U M :=
  match choice u with
  | some i => .base i
  | none => ClassList.denote u

abbrev interp (n : Numbers M) (lit : WfLiteral → U M) : RDF.Interp :=
  { ClassList.interp lit with iIri := denote, iext := extension n }

/-- Invariance.
Says: every datatype and facet name retains its assigned resource.
Does not say: the vocabulary is closed to other names. -/
theorem fixed_data {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    denote (M := M) u = name u := by
  have all : ∀ u ∈ datatypeNames ++ facetNames, choice u = none := by decide +kernel
  rw [denote,all u (List.mem_append.mpr h)]
  exact ClassList.fixed_data h

/-- Invariance.
Says: this assignment agrees with the collection model on the RDF
and RDFS vocabularies, including every container membership property.
Does not say: the property extensions are all unchanged. -/
theorem fixed_rdf {u : WfIri} (h : rdfVocabulary u ∨ rdfsVocabulary u) :
    denote (M := M) u = ClassList.denote u := by
  rw [denote,choice,if_pos (bne_iff_ne.mpr (MaximumRole.rdfByte h))]

variable (n : Numbers M) (lit : WfLiteral → U M)

/-- Preservation.
Says: every class membership in the new model held in the original.
Does not say: the converse holds for inverse functionality. -/
theorem old_type {x y : U M} (h : icext (interp n lit) x y) :
    icext (model M lit) x y :=
  (icext_iff lit x y).mpr (show classify x y from h).1

/-- Invariance.
Says: only the inverse functional property class can lose members.
Does not say: RDF property extensions are fixed. -/
theorem membership (x y : U M) (keep : tag y ≠ 35) :
    icext (interp n lit) x y ↔ icext (model M lit) x y :=
  (unchanged keep).trans (icext_iff lit x y).symm

#print axioms old_type
#print axioms membership
#print axioms fixed_data
#print axioms fixed_rdf
end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
