/-
OWL 2 Structural Specification (2012), §3.6, CP 1–5.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Canonical_Parsing_of_OWL_2_Ontologies
OWL 2 Mapping to RDF Graphs (2012), §3.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
-/
import L4Factoidal.OWL.MappingFirstReading
import L4Factoidal.OWL.MappingInputFailure

namespace L4Factoidal.OWL.Mapping.FirstReading
open L4Factoidal.RDF Struct Struct.Imports

variable {Id : Type}

/-- A possible root ontology from canonical parsing through CP 5 on
an all-RDF family. CP 6 and the document syntax checks are separate. -/
def Reads (r : FirstReading) (d : RdfInput Id) (o : StructuralOntology) : Prop :=
  ∃ (F : Index Id) (root : Id) (doc : Id → StructuralOntology),
    F.resolve = d.resolve ∧ r.Populated F d.fetch d.start root doc ∧ doc root = o

theorem populationFailure_iff (d : RdfInput Id) :
    d.PopulationFailure ↔ ¬ ∃ o, Reads .iriOrBlank d o := by
  constructor
  · rintro bad ⟨_,F,root,doc,res,ok,_⟩
    exact bad ⟨F,root,doc,res,(populated_iriOrBlank F _ _ _).mp ok⟩
  · rintro bad ⟨F,root,doc,res,ok⟩
    exact bad ⟨doc root,F,root,doc,res,(populated_iriOrBlank F _ _ _).mpr ok,rfl⟩

/-- With no IRI import, the root is the only reachable document.
Conversely, any such mapping extends to an index with the given
resolver, even when unrelated retrievals succeed. -/
theorem reads_no_imports (r : FirstReading) {d : RdfInput Id} {g : GraphDen}
    {root : Id} {o : StructuralOntology} (found : d.fetch d.start = some g)
    (resolved : d.resolve d.start = some root)
    (absent : ∀ x i, (⟨x,owlImports,.iri i⟩ : Triple) ∉ g) :
    Reads r d o ↔ r.Maps d.fetch g (fun _ _ => False) o := by
  rw [no_imports r absent]
  constructor
  · rintro ⟨F,k,doc,_,⟨index,parsed⟩,rfl⟩
    have eq := Option.some.inj (index.root_graph.symm.trans found)
    subst g
    have rootParse := parsed k .self
    rw [imported_eq,index.no_imported absent,
      (Includes.no_imports absent).mp (index.document k .self).2.1] at rootParse
    exact rootParse
  · intro parsed
    obtain ⟨h,unique,_⟩ := parsed.2
    let F : Index Id := ⟨d.resolve,fun _ => g,fun _ => g,fun _ => h⟩
    have unused (i : WfIri) : ¬ h.imports i :=
      fun used => absent _ i ((unique.1.2.2.2 i).mp used)
    have request (i : WfIri) : F.requested d.start root i ↔ i = d.start := by
      refine ⟨?_,Or.inl⟩
      rintro (eq | ⟨_,_,used⟩)
      · exact eq
      · exact (unused i used).elim
    have index : F.Analyzed d.fetch d.start root := by
      refine ⟨resolved,⟨[d.start],fun i => by simp [request]⟩,?_,?_⟩
      · intro i req
        rw [(request i).mp req]
        exact ⟨root,resolved,found⟩
      · exact fun _ _ => ⟨parsed.1,(Includes.no_imports absent).mpr rfl,parsed.1,unique⟩
    refine ⟨F,root,fun _ => o,rfl,⟨index,?_⟩,rfl⟩
    intro x path
    cases path with
    | self =>
      rw [imported_eq,index.no_imported absent]
      exact parsed
    | step _ edge =>
      obtain ⟨i,used,_⟩ := edge
      exact (unused i used).elim

#print axioms populationFailure_iff
#print axioms reads_no_imports
end L4Factoidal.OWL.Mapping.FirstReading
