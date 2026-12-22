/-
The Table 4 exclusion can depend on a triple that a literal-cell
reading of Table 5 will remove. This graph tests the two stages
before any later restrictions on the vocabulary of OWL 2 DL.
-/
import L4Factoidal.OWL.MappingListHeader

namespace L4Factoidal.OWL.Mapping.FirstReading.Tests
open L4Factoidal.RDF
open RedundantListTypes (clean mem_clean)

private def cell : Subject := .bnode "cell"
private def marker : Triple := ⟨cell,rdfType,.iri rdfList⟩
private def rows : List Triple :=
  [⟨cell,rdfType,.iri owlOntology⟩,
   ⟨.iri rdfList,rdfType,.iri owlOntology⟩,
   ⟨.iri rdfType,rdfType,.iri owlOntologyProperty⟩,
   marker,
   ⟨cell,rdfFirst,.literal (Literal.string "v")⟩,
   ⟨cell,rdfRest,.iri rdfNil⟩]
private def g := GraphDen.ofList rows
private def h : Header := ⟨cell,none,fun _ => False⟩

private theorem raw_candidate : Header.Candidate g cell := by
  refine ⟨by simp [g,rows],?_⟩
  rintro ⟨t,mem,obj,_⟩
  have never : ∀ u ∈ rows, u.o ≠ cell.toTerm := by decide
  exact never t mem obj

private theorem raw_unique : Header.Unique g h := by
  rw [Header.unique_iff]
  refine ⟨⟨raw_candidate,?_⟩,fun i => by simp [h,cell,Header.Version],?_⟩
  · intro s cand
    have typed : ∀ t ∈ rows, t.p = rdfType → t.o = .iri owlOntology →
        t.s = cell ∨ t.s = .iri rdfList := by decide
    rcases typed _ cand.1 rfl rfl with same | other
    · exact same
    · exfalso
      apply cand.2
      exact ⟨marker,by simp [g,rows],by rw [show s = .iri rdfList from other]; rfl,
        raw_candidate.1,by simp [g,rows,marker]⟩
  · intro i
    have none : ∀ u ∈ rows, u.p ≠ owlImports := by decide
    exact ⟨False.elim,fun hit => none _ hit rfl⟩

private theorem clean_cell : Header.Candidate (clean g) cell := by
  refine ⟨mem_clean.mpr ⟨raw_candidate.1,fun r =>
    (by decide : owlOntology ≠ rdfList) (Term.iri.inj r.2.1)⟩,?_⟩
  rintro ⟨t,mem,obj,_⟩
  exact (by decide : ∀ u ∈ rows, u.o ≠ cell.toTerm) t (RedundantListTypes.subset _ mem) obj

private theorem clean_list : Header.Candidate (clean g) (.iri rdfList) := by
  refine ⟨mem_clean.mpr ⟨by simp [g,rows],fun r =>
    (by decide : owlOntology ≠ rdfList) (Term.iri.inj r.2.1)⟩,?_⟩
  rintro ⟨t,mem,obj,_⟩
  have only : ∀ u ∈ rows, u.o = .iri rdfList → u = marker := by decide
  have eq := only t (RedundantListTypes.subset _ mem) obj
  subst t
  exact (mem_clean.mp mem).2 ⟨rfl,rfl,
    ⟨Literal.string "v",by rw [g,GraphDen.mem_ofList]; decide⟩,
    ⟨.iri rdfNil,by rw [g,GraphDen.mem_ofList]; decide⟩⟩

/-- In the input, the arc from cell to rdf:List forbids rdf:List
as a header. Deleting the marker creates two competing candidates. -/
theorem premature_cleaning :
    Input g ∧ Header.Unique g h ∧ ¬ ∃ k, Header.Unique (clean g) k := by
  refine ⟨?_,raw_unique,?_⟩
  · intro t mem
    simp only [g,GraphDen.mem_ofList,rows,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact True.intro | rfl
  · rintro ⟨k,unique⟩
    have sole := ((Header.unique_iff _ _).mp unique).1.2
    exact (by decide : cell ≠ .iri rdfList)
      ((sole _ clean_cell).trans (sole _ clean_list).symm)

#print axioms premature_cleaning
end L4Factoidal.OWL.Mapping.FirstReading.Tests
