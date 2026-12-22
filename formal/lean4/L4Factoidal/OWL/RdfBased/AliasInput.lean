/-
Syntax checks shared by the RDF 2004 resource-graph model clients.
The external IRI predicate and the implementation's syntactic guard
have separate roles.
-/
import L4Factoidal.OWL.RdfBased.SharedRestrictionTransfer
import L4Factoidal.RDF.IriSyntax

namespace L4Factoidal.OWL.RdfBased.AliasInput
open L4Factoidal.RDF Spec2004 SharedRestrictionCheck

def input (u : WfIri) : Bool :=
  isAbsoluteIri u.val && u.val.toList.all fun c =>
    decide (0x20 ≤ c.toNat ∧ (c.toNat < 0x7f ∨ 0x9f < c.toNat))

def names (t : Triple) : Bool :=
  input t.p && (match t.s with | .iri u => input u | .bnode _ => true) &&
    (match t.o with | .iri u => input u | .bnode _ => true | _ => false)

/-- The project's IRI recogniser does not supply an RFC 3987 proof.
The caller specifies the external syntax and its relation to the test. -/
theorem valid {σ : Syntax} (syntaxOk : ∀ u : WfIri, isAbsoluteIri u.val = true → σ.absolute u)
    {xs : List Triple} (hx : resourceOnly xs = true) (ok : xs.all names = true) :
    (graph2004 xs hx).Valid σ := by
  have ref (u : WfIri) (h : input u = true) : σ.Reference u := by
    simp only [input,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    exact ⟨h.2,syntaxOk u h.1⟩
  let v : Vocabulary := ⟨σ.Reference,fun _ => False,fun _ => False⟩
  have hv : v.Valid σ := ⟨fun _ h => h,fun _ h => h.elim,fun _ h => h.elim⟩
  apply hv.graph
  rintro ⟨s,q,o⟩ ⟨proj,mem⟩
  have hit := List.all_eq_true.mp ok _ mem
  simp only [names,Statement.project,Bool.and_eq_true] at hit
  obtain ⟨⟨pred,sub⟩,obj⟩ := hit
  refine ⟨?_,ref _ pred,?_⟩
  · cases s with
    | iri => exact ref _ sub
    | bnode => trivial
  · cases o with
    | iri => exact ref _ obj
    | bnode => trivial
    | typed => contradiction
    | plain l => obtain ⟨_,_ | _⟩ := l <;> contradiction

#print axioms valid
end L4Factoidal.OWL.RdfBased.AliasInput
