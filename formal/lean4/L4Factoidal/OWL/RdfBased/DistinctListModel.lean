/-
An existence proof for the distinct list search in OWL 2 RDF-Based
Semantics (2012), Table 5.10. The list entries denote four different
resources in an interpretation of the complete tables. Only this
witness assigns those resources to the names selected by the checker.
-/
import L4Factoidal.OWL.RdfBased.DistinctListCheck
import L4Factoidal.OWL.RdfBased.ClassListConsistency

namespace L4Factoidal.OWL.RdfBased.DistinctListCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)

variable {M : Family} (lit : WfLiteral → U M) (a : BnodeAssignment (U M))
local notation "J" => ClassList.interp lit

private theorem basic_holds : GraphDen.HoldsAll J a (.ofList basic) := by
  have h := (ClassList.vocabulary lit false).classes
  intro t ht
  simp only [GraphDen.mem_ofList,basic,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ClassList.universal lit Model.Expanded.nil
  · exact h.thing.2 _
  · exact (h.cls.2 _).mpr h.thing.1
  · exact h.thing.1

private theorem cell_holds {s x t : WfIri} (cell : (s,x,t) ∈ cells) :
    GraphDen.HoldsAll J a (.ofList (cellFacts s x t)) := by
  simp only [cells,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at cell
  have link : (J).iext ((J).iIri owlMembers) Model.Expanded.nil ((J).iIri s) := by
    refine (ClassList.members lit _ _).mpr (.inr (.inr ⟨rfl,?_⟩))
    rcases cell with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
    · exact .inl rfl
  intro tr ht
  simp only [GraphDen.mem_ofList,cellFacts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ClassList.universal lit ((J).iIri s)
  · apply (ClassList.first lit ((J).iIri s) ((J).iIri x)).mpr
    rcases cell with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> rfl
  · apply (ClassList.rest lit ((J).iIri s) ((J).iIri t)).mpr
    rcases cell with ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ <;>
      exact ⟨(by intro h; cases h),rfl⟩
  · exact link
  · exact link
  · exact ClassList.universal lit ((J).iIri x)
  · exact ClassList.universal lit ((J).iIri x)

theorem sound : GraphDen.HoldsAll J a (.ofList facts) := by
  intro tr ht
  rw [GraphDen.mem_ofList,facts,List.mem_append] at ht
  rcases ht with base | rest
  · exact basic_holds lit a tr base
  · obtain ⟨⟨s,x,t⟩,cell,mem⟩ := List.mem_flatMap.mp rest
    exact cell_holds lit a cell tr mem

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {xs : List Triple}

theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  let b := ClassList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := ClassList.interpretation _ b multiple
  obtain ⟨_,sat⟩ := BasisAssignment.witness b (plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well (holds (sound _ _) ok)
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,sat⟩

theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 xs hx) :=
  consistent_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (names ok)) ok

#print axioms sound
#print axioms consistent_valid
#print axioms consistent
end L4Factoidal.OWL.RdfBased.DistinctListCheck
