/-
An OWL 2 RDF-Based interpretation in which all resources are literal
values. This permits a data property to have every pair as its extension.
The choice belongs to this witness. The semantic tables still quantify
over interpretations with other choices of the literal domain.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.AllValues
open L4Factoidal.RDF RL VocabularyTables Spec2004

variable {M : Family}

/-- The six changes to the collection model. The byte at position 43
allows a single proof for all container membership properties. -/
private def choice (u : WfIri) : Option Point :=
  let bs := u.val.toByteArray.data.toList
  if bs[43]? == some 95 then none else
  if bs[21]? == some 48 then
    if u == RDFS.rdfsLiteral then some (cc 4) else
    if u == RDFS.rdfsDatatype then some (cc 0) else none
  else if bs[21]? == some 50 then
    if bs[30]? == some 68 && u == owlDataRange then some (cc 0) else
    if bs[30]? == some 68 && u == owlDatatypeProperty then some (cc 1) else
    if bs[30]? == some 116 && u == owlTopDataProperty then some (pp 13) else
    if bs[30]? == some 116 && u == owlTargetValue then some (pp 21) else none
  else none

def denote (u : WfIri) : U M :=
  match choice u with
  | some i => .base i
  | none => ClassList.denote u

abbrev interp (lit : WfLiteral → U M) : RDF.Interp :=
  { ClassList.interp lit with iIri := denote }

theorem literalName : denote (M := M) RDFS.rdfsLiteral = cls 4 := rfl
theorem datatypeName : denote (M := M) RDFS.rdfsDatatype = cls 0 := rfl
theorem rangeName : denote (M := M) owlDataRange = cls 0 := rfl
theorem propertyName : denote (M := M) owlDatatypeProperty = cls 1 := rfl
theorem topName : denote (M := M) owlTopDataProperty = prop 13 := rfl
theorem targetName : denote (M := M) owlTargetValue = prop 21 := rfl

theorem fixed_data {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    denote (M := M) u = name u := by
  have all : ∀ u ∈ datatypeNames ++ facetNames, choice u = none := by decide +kernel
  rw [denote,all u (List.mem_append.mpr h)]
  exact ClassList.fixed_data h

theorem fixed_ordinal {u : WfIri} (h : IsRdfMemberIri u) :
    denote (M := M) u = ClassList.denote u := by
  have mark : u.val.toByteArray.data.toList[43]? = some 95 := by
    obtain ⟨n,eq,_⟩ := h
    rw [eq]
    simp only [rdfMemberIriStr,String.toByteArray_append,ByteArray.data_append,
      Array.toList_append,List.append_assoc]
    have len : rdfNamespace.toByteArray.data.toList.length = 43 := by decide +kernel
    rw [← len,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  simp [denote,choice,mark]

/-- The fixed RDF and RDFS rows affected by the new name assignment. -/
def changed : List (WfIri × WfIri × WfIri) :=
  [(RDFS.rdfsComment,rdfsRange,RDFS.rdfsLiteral),
   (RDFS.rdfsLabel,rdfsRange,RDFS.rdfsLiteral),
   (rdfXMLLiteral,rdfType,RDFS.rdfsDatatype),
   (rdfXMLLiteral,rdfsSubClassOf,RDFS.rdfsLiteral),
   (RDFS.rdfsDatatype,rdfsSubClassOf,RDFS.rdfsClass)]

theorem rows {s p b : WfIri} (h : (s,p,b) ∈ rdfRows ++ rdfsRows) :
    (s,p,b) ∈ changed ∨ (denote (M := M) s = ClassList.denote s ∧
      denote (M := M) p = ClassList.denote p ∧ denote (M := M) b = ClassList.denote b) := by
  have cover : ∀ t ∈ rdfRows ++ rdfsRows, t ∈ changed ∨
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
end L4Factoidal.OWL.RdfBased.Model.Expanded.AllValues
