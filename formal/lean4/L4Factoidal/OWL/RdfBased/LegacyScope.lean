/-
OWL 2 RDF-Based Semantics (2012) §4.5, RDF 2004 Semantics §1.4.
A resource triple can use IRIs from the premise or from the mandatory
vocabulary. The denotation function alone cannot justify a fresh name.
-/
import L4Factoidal.OWL.RdfBased.SharedRestrictionTransfer

namespace L4Factoidal.OWL.RdfBased.Legacy
open L4Factoidal.RDF Spec2004 SharedRestrictionCheck VocabularyTables

def occurs (u : WfIri) (t : Triple) : Bool :=
  decide (t.s = .iri u ∨ t.p = u ∨ t.o = .iri u)

def available (xs : List Triple) (u : WfIri) : Bool :=
  xs.any (occurs u) || decide (u ∈ rdfNames ∨ u ∈ rdfsNames ∨ u ∈ Names.owlNames ∨
    u ∈ datatypeNames ∨ u ∈ facetNames) || (memberDigits? u.val).isSome

def inScope (xs : List Triple) (t : Triple) : Bool :=
  available xs t.p &&
    (match t.s with
     | .iri u => available xs u
     | .bnode _ => true) &&
    (match t.o with
     | .iri u => available xs u
     | .bnode _ => true
     | _ => false)

theorem scope_congr {xs xs' : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ xs') :
    inScope xs = inScope xs' := by
  have eq : available xs = available xs' := by
    funext u
    apply Bool.eq_iff_iff.mpr
    simp only [available,Bool.or_eq_true,List.any_eq_true,same]
  funext t
  unfold inScope
  rw [eq]

variable {xs ys : List Triple} {v : Vocabulary}
  {i : RDF.Interp} {l : Assignment i} {xml : String → Option i.idom}

private theorem from_premise {u : WfIri} {hx : resourceOnly xs = true}
    (cover : v.Covers (graph2004 xs hx)) (seen : xs.any (occurs u) = true) : v.iri u := by
  obtain ⟨t,mem,hit⟩ := List.any_eq_true.mp seen
  have proj : t ∈ (graph2004 xs hx).project (projectable hx) := by
    rw [project_resource,GraphDen.mem_ofList]
    exact mem
  obtain ⟨a,ha,rfl⟩ := Graph2004.mem_project_iff.mp proj
  apply (Vocabulary.covers_iff.mp cover).1
  refine ⟨a,ha,?_⟩
  rcases of_decide_eq_true hit with sub | pred | obj
  · exact .inl sub
  · exact .inr (.inl pred)
  · right; right
    obtain ⟨s,p,o⟩ := a
    cases o with
    | iri => exact congrArg Object.iri (Term.iri.inj obj)
    | bnode | typed => contradiction
    | plain a => obtain ⟨_,_ | _⟩ := a <;> contradiction

theorem known {hx : resourceOnly xs = true} (cover : v.Covers (graph2004 xs hx))
    (rdf : Rdfs v l xml) (names : Names.required v.iri)
    (u : WfIri) (h : available xs u = true) : v.iri u := by
  simp only [available,Bool.or_eq_true,decide_eq_true_eq,memberDigits_isSome_iff] at h
  rcases h with ((a | b | c | d | e | f) | g)
  · exact from_premise cover a
  · exact rdf.names u (.inl b)
  · exact rdf.schemaNames u c
  · exact names.1 u d
  · exact names.2.1 u e
  · exact names.2.2 u f
  · exact rdf.names u (.inr g)

theorem covered {hx : resourceOnly xs = true} {hy : resourceOnly ys = true}
    (cover : v.Covers (graph2004 xs hx)) (rdf : Rdfs v l xml) (names : Names.required v.iri)
    (scope : ∀ t ∈ ys, inScope xs t = true) :
    v.Covers (graph2004 ys hy) := by
  rintro ⟨s,p,o⟩ ⟨ok,mem⟩
  have h := scope _ mem
  simp only [inScope,Statement.project,Bool.and_eq_true] at h
  obtain ⟨⟨pred,sub⟩,obj⟩ := h
  refine ⟨?_,known cover rdf names _ pred,?_⟩
  · cases s with
    | iri => exact known cover rdf names _ sub
    | bnode => trivial
  · cases o with
    | iri => exact known cover rdf names _ obj
    | bnode => trivial
    | typed => contradiction
    | plain a => obtain ⟨_,_ | _⟩ := a <;> contradiction

#print axioms scope_congr
#print axioms covered
end L4Factoidal.OWL.RdfBased.Legacy
