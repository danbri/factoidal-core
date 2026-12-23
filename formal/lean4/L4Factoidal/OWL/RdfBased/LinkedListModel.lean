/-
Soundness of searching for a joint collection and restriction model.
Every input statement uses the same denotations, literal assignment
and property extensions. The two finite diagrams can be combined
because the new interpretation agrees on each of their ground facts.
-/
import L4Factoidal.OWL.RdfBased.LinkedListCheck
import L4Factoidal.OWL.RdfBased.ClassListModel
import L4Factoidal.OWL.RdfBased.RestrictionModel
import L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedListExistence
import L4Factoidal.OWL.RdfBased.BasisAssignment

namespace L4Factoidal.OWL.RdfBased.LinkedListCheck
open L4Factoidal.RDF Spec2004 SharedRestrictionCheck Model.Expanded
open JointDatatypes (rdf)

section
variable {M : Family} (lit : WfLiteral → U M) (a : BnodeAssignment (U M))
local notation "J" => LinkedList.interp lit

private theorem collections : GraphDen.HoldsAll J a (.ofList ClassListCheck.facts) := by
  have h := ClassListCheck.sound lit a
  simp only [GraphDen.HoldsAll,GraphDen.mem_ofList,ClassListCheck.facts,ClassListCheck.basic,
    ClassListCheck.singleton,ClassListCheck.cells,List.flatMap_cons,List.flatMap_nil,
    ClassListCheck.cellFacts,List.cons_append,List.nil_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true] at h ⊢
  exact h

private theorem restrictions : GraphDen.HoldsAll J a (.ofList RestrictionModelCheck.facts) := by
  have h := RestrictionModelCheck.sound lit a
  simp only [GraphDen.HoldsAll,GraphDen.mem_ofList,RestrictionModelCheck.facts,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at h ⊢
  exact h

/-- Joint witness.
Says: both diagrams hold with the same name assignment and relations.
Does not say: models of arbitrary diagrams can be combined. -/
theorem sound : GraphDen.HoldsAll J a (.ofList facts) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact collections lit a t h
  · exact restrictions lit a t h
end

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {xs : List Triple}

/-- Consistency for every supported parameter setting.
Says: An accepted resource graph has an OWL 2 RDF-Based model at
the joint map whenever the stated vocabulary and syntax premises hold.
Does not say: a failed check refutes a graph. -/
theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = graph2004 xs hx) := by
  let b := LinkedList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := LinkedList.interpretation _ b multiple
  obtain ⟨_,result⟩ := BasisAssignment.witness b (plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well (holds (sound _ _) ok)
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,result⟩

theorem consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 xs hx) :=
  consistent_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx (names ok)) ok

#print axioms sound
#print axioms consistent_valid
#print axioms consistent
end L4Factoidal.OWL.RdfBased.LinkedListCheck
