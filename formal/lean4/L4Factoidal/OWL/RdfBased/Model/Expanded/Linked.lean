/-
A second OWL 2 RDF-Based interpretation, Tables 5.2, 5.3 and 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Change the interpretation of five OWL names. Keep the domain, the
extension of each property resource and the assignment of literal
values fixed. The original model remains available for comparison.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Interpretation
import L4Factoidal.RDF.Spec2004

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Linked
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)

/-- The byte test screens OWL names before full IRI comparisons. -/
private def choice (u : WfIri) : Option Point :=
  if u.val.toByteArray.data.toList[21]? != some 50 then none else
  if u == owlRestriction then some (cc 0) else
  if u == owlOnProperty then some (pp 15) else
  if u == owlSomeValuesFrom || u == owlAllValuesFrom || u == owlHasValue then some (pp 6)
  else none

/-- Reuse the same five restriction denotations with different
assignments of the remaining names. The table laws must still be
proved for each combined interpretation. -/
def assign (base : WfIri → U M) (u : WfIri) : U M :=
  match choice u with
  | some i => .base i
  | none => base u

def denote (u : WfIri) : U M := assign name u

abbrev interp : RDF.Interp :=
  { model M lit with iIri := denote }

theorem restriction : denote (M := M) owlRestriction = cls 0 := rfl
theorem onProperty : denote (M := M) owlOnProperty = prop 15 := rfl
theorem someValues : denote (M := M) owlSomeValuesFrom = prop 6 := rfl
theorem allValues : denote (M := M) owlAllValuesFrom = prop 6 := rfl
theorem hasValue : denote (M := M) owlHasValue = prop 6 := rfl

theorem assign_data (base : WfIri → U M) {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    assign base u = base u := by
  have all : ∀ u ∈ datatypeNames ++ facetNames, choice u = none := by decide +kernel
  rw [assign,all u (List.mem_append.mpr h)]

open Spec2004

theorem assign_rdf (base : WfIri → U M) {u : WfIri} (h : rdfVocabulary u ∨ rdfsVocabulary u) :
    assign base u = base u := by
  have all : ∀ u ∈ Spec2004.rdfNames ++ rdfsNames, choice u = none := by decide +kernel
  have same : choice u = none := by
    rcases h with (fixed | ⟨n,eq,_⟩) | schema
    · exact all u (List.mem_append_left _ fixed)
    · have byte : u.val.toByteArray.data.toList[21]? ≠ some 50 := by
        rw [eq,rdfMemberIriStr,String.toByteArray_append,ByteArray.data_append,
          Array.toList_append,List.getElem?_append_left (by decide +kernel)]
        decide +kernel
      rw [choice,if_pos (bne_iff_ne.mpr byte)]
    · exact all u (List.mem_append_right _ schema)
  rw [assign,same]

theorem fixed_data {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    denote (M := M) u = name u := assign_data name h

theorem fixed_rdf {u : WfIri} (h : rdfVocabulary u ∨ rdfsVocabulary u) :
    denote (M := M) u = name u := assign_rdf name h

#print axioms assign_data
#print axioms assign_rdf
#print axioms fixed_rdf
#print axioms fixed_data
end L4Factoidal.OWL.RdfBased.Model.Expanded.Linked
