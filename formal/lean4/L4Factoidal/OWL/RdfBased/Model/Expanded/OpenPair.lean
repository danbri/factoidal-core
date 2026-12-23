/-
An interpretation for graphs with open rdf:rest tails and lower bounds.
RDF Semantics (2004) §§3–4 and OWL 2 RDF-Based Semantics (2012) §5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

AllValues supplies LV = IR. Keep its interpretation of datatypes,
use the lower-bound relation of MinimumRole, and choose a rest
relation that never reaches rdf:nil. These aliases belong only to
this witness. In particular, the RDF namespace IRI is an ordinary
IRI here, with no special treatment by the parser or semantics.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.AllValues
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumVocabulary

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
open L4Factoidal.RDF RL VocabularyTables Spec2004

variable {M : Family}

private def terminator : WfIri := ⟨rdfNamespace,rfl⟩

/-- First check local bytes, then compare the complete names. -/
private def choice (u : WfIri) : Option Point :=
  let bs := u.val.toByteArray.data.toList
  if bs[43]? == some 95 then none else
  if bs[21]? == some 57 then
    if bs[43]? == some 102 && u == rdfFirst then some (pp 13) else
    if bs[43]? == some 114 && u == rdfRest then some (pp 0) else
    if bs[43]? == none && u == terminator then some (cc 4) else none
  else if bs[21]? == some 50 then
    if bs[30]? == some 82 && u == owlRestriction then some (cc 0) else
    if bs[30]? == some 111 && u == owlOnProperty then some (pp 15) else
    if bs[30]? == some 109 && u == owlMinCardinality then some (pp 17) else
    if bs[30]? == some 111 && u == owlOneOf then some (pp 28) else
    if bs[30]? == some 97 && u == owlAllValuesFrom then some (pp 6) else none
  else none

def denote (u : WfIri) : U M :=
  match choice u with
  | some i => .base i
  | none => AllValues.denote u

abbrev interp (n : MaximumRole.Numbers M) (lit : WfLiteral → U M) : RDF.Interp :=
  { MinimumRole.interp n lit with iIri := denote }

/-- This interpretation leaves every datatype and facet fixed. -/
theorem fixed_data {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    denote (M := M) u = name u := by
  have all : ∀ u ∈ datatypeNames ++ facetNames, choice u = none := by decide +kernel
  rw [denote,all u (List.mem_append.mpr h)]
  exact AllValues.fixed_data h

/-- The local-name test excludes all container membership properties. -/
theorem fixed_ordinal {u : WfIri} (h : IsRdfMemberIri u) :
    denote (M := M) u = AllValues.denote u := by
  have mark : u.val.toByteArray.data.toList[43]? = some 95 := by
    obtain ⟨n,eq,_⟩ := h
    rw [eq]
    simp only [rdfMemberIriStr,String.toByteArray_append,ByteArray.data_append,
      Array.toList_append,List.append_assoc]
    have len : rdfNamespace.toByteArray.data.toList.length = 43 := by decide +kernel
    rw [← len,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  simp [denote,choice,mark]

/-- Every affected RDF or RDFS axiom belongs to the finite list of
collection rows. The basis proof verifies these rows separately. -/
theorem rows {s p b : WfIri} (h : (s,p,b) ∈ rdfRows ++ rdfsRows) :
    (s,p,b) ∈ ClassList.changed ∨ (denote (M := M) s = AllValues.denote s ∧
      denote (M := M) p = AllValues.denote p ∧ denote (M := M) b = AllValues.denote b) := by
  have cover : ∀ t ∈ rdfRows ++ rdfsRows, t ∈ ClassList.changed ∨
      (choice t.1 = none ∧ choice t.2.1 = none ∧ choice t.2.2 = none) := by decide +kernel
  rcases cover _ h with ch | ⟨a,d,e⟩
  · exact .inl ch
  · right
    change choice s = none at a
    change choice p = none at d
    change choice b = none at e
    simp [denote,a,d,e]

#print axioms fixed_data
#print axioms fixed_ordinal
#print axioms rows
end L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
