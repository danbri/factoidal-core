/-
A bridge for OWL 2 RDF-Based Semantics §5 sequence expressions.
The projected graph need not determine a unique RDF 2004 graph.
Each list member is interpreted via a statement of the actual graph.
-/
import L4Factoidal.OWL.RdfBased.Conditions
import L4Factoidal.RDF.Spec2004

namespace L4Factoidal.OWL.RdfBased.ProjectedSequence
open L4Factoidal.RDF Spec2004 RL

variable {g : Graph2004} {pg : g.Projectable} {i : RDF.Interp}
    {l : Assignment i} {a : BnodeAssignment i.idom}
    (sat : ∀ t, g t → Holds l a t)

theorem resource {o : Object} {ok : o.Projectable} {s : Subject}
    (eq : o.project ok = s.toTerm) :
    l.object a o = denotSubject i a s := by
  cases o with
  | plain x => obtain ⟨_,_ | _⟩ := x <;> cases s <;> contradiction
  | typed => cases s <;> contradiction
  | iri | bnode => cases s <;> cases eq <;> rfl

include sat

theorem edge {s : Subject} {p : WfIri} {u : Term}
    (hit : (⟨s,p,u⟩ : Triple) ∈ g.project pg) :
    ∃ (o : Object) (ok : o.Projectable), o.project ok = u ∧
      i.iext (i.iIri p) (denotSubject i a s) (l.object a o) := by
  obtain ⟨⟨s',p',o⟩,ht,eq⟩ := Graph2004.mem_project_iff.mp hit
  have ⟨es,ep,eo⟩ := Triple.mk.inj eq
  subst s p
  exact ⟨o,pg _ ht,eo,(sat _ ht).2⟩

/-- One blank assignment for the head, every element and every cell.
Length is preserved even if two terms or two cells co-denote. -/
theorem sequence {u : Term} {es : List Term}
    (read : RL.Collection (g.project pg) u es) :
    ∀ (o : Object) (ok : o.Projectable), o.project ok = u →
      ∃ vs, vs.length = es.length ∧ SeqIs i (l.object a o) vs := by
  induction read with
  | nil =>
    intro o ok eq
    exact ⟨[],rfl,resource (s := .iri rdfNil) eq⟩
  | @cons s _ _ _ first rest _ ih =>
    intro o ok eq
    obtain ⟨x,_,_,hx⟩ := edge sat first
    obtain ⟨t,pt,et,ht⟩ := edge sat rest
    obtain ⟨vs,len,seq⟩ := ih t pt et
    rw [resource (s := s) eq]
    exact ⟨l.object a x :: vs,congrArg Nat.succ len,l.object a t,hx,ht,seq⟩

#print axioms resource
#print axioms edge
#print axioms sequence
end L4Factoidal.OWL.RdfBased.ProjectedSequence
