/-
An interpretation with class, individual and property lists. Each cell uses a resource already in
the expanded domain. The interpretation can choose these aliases
without requiring them in other models.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListMasks
import L4Factoidal.OWL.RdfBased.Model.Expanded.Interpretation
import L4Factoidal.RDF.Spec2004

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family}

/-- Internal name for the class whose extension is exactly {rdf:nil}. -/
def enumerated : WfIri := ⟨"urn:factoidal:singleton-nil",rfl⟩

/-- Auxiliary names used only when constructing model witnesses. -/
def singletonRole : WfIri := ⟨"urn:factoidal:singleton-role",rfl⟩
def dataKeyProperty : WfIri := ⟨"urn:factoidal:data-key-property",rfl⟩
def classHead : WfIri := ⟨"urn:factoidal:class-head",rfl⟩
def classTail : WfIri := ⟨"urn:factoidal:class-tail",rfl⟩
def roleValue : WfIri := ⟨"urn:factoidal:role-value",rfl⟩
def dataKeyCell : WfIri := ⟨"urn:factoidal:data-key-cell",rfl⟩
def dataHead : WfIri := ⟨"urn:factoidal:data-head",rfl⟩
def dataTail : WfIri := ⟨"urn:factoidal:data-tail",rfl⟩
def dataLeft : WfIri := ⟨"urn:factoidal:data-left",rfl⟩
def dataRight : WfIri := ⟨"urn:factoidal:data-right",rfl⟩

/-- Screen full-name comparisons by the first local byte of each
namespace. Index 43 also separates all RDF container properties. -/
private def choice (u : WfIri) : Option Point :=
  let bs := u.val.toByteArray.data.toList
  if bs[43]? == some 95 then none else
  if bs[0]? == some 117 then
    if u == singletonRole then some (pp 31) else
    if u == enumerated then some (cc 8) else
    if u == dataKeyProperty then some (pp 17) else
    if u == classHead then some (cc 18) else
    if u == classTail then some (cc 19) else
    if u == roleValue then some 47 else
    if u == dataKeyCell then some (cc 17) else
    if u == dataHead then some 58 else
    if u == dataTail then some 59 else
    if u == dataLeft then some (pp 34) else
    if u == dataRight then some (pp 35) else none
  else
  if bs[21]? == some 57 then
    if bs[43]? == some 76 && u == RDFS.rdfList then some (cc 4) else
    if bs[43]? == some 102 && u == rdfFirst then some (pp 25) else
    if bs[43]? == some 114 && u == rdfRest then some (pp 26) else none
  else if bs[21]? == some 50 then
    if bs[30]? == some 105 && u == owlIntersectionOf then some (pp 27) else
    if bs[30]? == some 117 && u == owlUnionOf then some (pp 28) else
    if bs[30]? == some 100 && u == owlDisjointUnionOf then some (pp 29) else
    if (bs[30]? == some 109 && u == owlMembers) ||
        (bs[30]? == some 100 && u == owlDistinctMembers) then some (pp 30) else
    if bs[30]? == some 65 && u == owlAllDisjointClasses then some (cc 0) else
    if bs[30]? == some 65 && u == owlAllDisjointProperties then some (cc 1) else none
  else none

def denote (u : WfIri) : U M :=
  match choice u with
  | some i => .base i
  | none => name u

abbrev interp (lit : WfLiteral → U M) : RDF.Interp :=
  { model M lit with iIri := denote }

theorem listName : denote (M := M) RDFS.rdfList = cls 4 := rfl
theorem firstName : denote (M := M) rdfFirst = prop 25 := rfl
theorem restName : denote (M := M) rdfRest = prop 26 := rfl
theorem intersectionName : denote (M := M) owlIntersectionOf = prop 27 := rfl
theorem unionName : denote (M := M) owlUnionOf = prop 28 := rfl
theorem disjointName : denote (M := M) owlDisjointUnionOf = prop 29 := rfl
theorem membersName : denote (M := M) owlMembers = prop 30 := rfl
theorem distinctName : denote (M := M) owlDistinctMembers = prop 30 := rfl
theorem roleName : denote (M := M) singletonRole = prop 31 := rfl
theorem singletonName : denote (M := M) enumerated = cls 8 := rfl
theorem dataPropertyName : denote (M := M) dataKeyProperty = prop 17 := rfl
theorem dataCellName : denote (M := M) dataKeyCell = cls 17 := rfl
theorem dataHeadName : denote (M := M) dataHead = .base 58 := rfl
theorem dataTailName : denote (M := M) dataTail = .base 59 := rfl
theorem dataLeftName : denote (M := M) dataLeft = prop 34 := rfl
theorem dataRightName : denote (M := M) dataRight = prop 35 := rfl
theorem headName : denote (M := M) classHead = cls 18 := rfl
theorem tailName : denote (M := M) classTail = cls 19 := rfl
theorem valueName : denote (M := M) roleValue = .base 47 := rfl
theorem classMarker : denote (M := M) owlAllDisjointClasses = cls 0 := rfl
theorem markerName : denote (M := M) owlAllDisjointProperties = cls 1 := rfl

theorem fixed_data {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    denote (M := M) u = name u := by
  have all : ∀ u ∈ datatypeNames ++ facetNames, choice u = none := by decide +kernel
  rw [denote,all u (List.mem_append.mpr h)]

open Spec2004

theorem fixed_ordinal {u : WfIri} (h : IsRdfMemberIri u) :
    denote (M := M) u = name u := by
  have mark : u.val.toByteArray.data.toList[43]? = some 95 := by
    obtain ⟨n,eq,_⟩ := h
    rw [eq]
    simp only [rdfMemberIriStr,String.toByteArray_append,ByteArray.data_append,
      Array.toList_append,List.append_assoc]
    have len : rdfNamespace.toByteArray.data.toList.length = 43 := by decide +kernel
    rw [← len,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  simp [denote,choice,mark]

/-- Only these seven rows require new proofs for the finite RDF
and RDFS axiom tables. -/
def changed : List (WfIri × WfIri × WfIri) :=
  [(rdfFirst, rdfType, RDFS.rdfProperty), (rdfRest, rdfType, RDFS.rdfProperty),
   (rdfNil, rdfType, RDFS.rdfList), (rdfFirst, rdfsDomain, RDFS.rdfList),
   (rdfRest, rdfsDomain, RDFS.rdfList), (rdfFirst, rdfsRange, RDFS.rdfsResource),
   (rdfRest, rdfsRange, RDFS.rdfList)]

theorem rows {s p b : WfIri} (h : (s,p,b) ∈ rdfRows ++ rdfsRows) :
    (s,p,b) ∈ changed ∨ (denote (M := M) s = name s ∧ denote (M := M) p = name p ∧
      denote (M := M) b = name b) := by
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
#print axioms dataHeadName
#print axioms dataTailName
#print axioms dataLeftName
#print axioms dataRightName
#print axioms fixed_ordinal
#print axioms rows
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
