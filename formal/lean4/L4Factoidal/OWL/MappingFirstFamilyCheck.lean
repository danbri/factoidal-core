/-
Check a complete finite lookup table of RDF graphs. Absence of a
complete literal cell in every input alone does not suffice, since
headerless includes can connect through shared IRIs.
-/
import L4Factoidal.OWL.MappingFirstConformance
import L4Factoidal.OWL.MappingFirstCheck
import L4Factoidal.OWL.MappingHeaderFailureCheck
import L4Factoidal.OWL.MappingInputFailure

namespace L4Factoidal.OWL.Mapping.FirstCheck
open L4Factoidal.RDF FirstReading HeaderFailureCheck

abbrev Documents := List (WfIri × FiniteGraph)
def fetch (docs : Documents) : Fetch := fun i => docs.lookup i

private def noType (xs : List Triple) : Bool :=
  !xs.any fun t => t.p == rdfType && t.o == .iri rdfList

private theorem noType_iff (xs : List Triple) :
    noType xs = true ↔ NoListType (.ofList xs) := by
  simp only [noType, Bool.not_eq_true', ← Bool.not_eq_true,
    List.any_eq_true,Bool.and_eq_true,beq_iff_eq,NoListType,GraphDen.mem_ofList]
  constructor
  · exact fun no x mem => no ⟨⟨x,rdfType,.iri rdfList⟩,mem,rfl,rfl⟩
  · rintro no ⟨⟨x,p,o⟩,mem,rfl,rfl⟩
    exact no x mem

private def unchanged := FiniteGraph.lift fixed (by
  intro xs ys eq
  rw [Bool.eq_iff_iff,fixed_iff,fixed_iff,eq])

private def absent := FiniteGraph.lift noType (by
  intro xs ys eq
  rw [Bool.eq_iff_iff,noType_iff,noType_iff,eq])

def agree (docs : Documents) : Bool :=
  docs.all (fun p => unchanged p.2 && !headerless p.2) || docs.all (fun p => absent p.2)

private theorem retrieved {docs : Documents} {i : WfIri} {g : GraphDen}
    (hit : den (fetch docs) i = some g) :
    ∃ d, (i,d) ∈ docs ∧ d.denote = g := by
  obtain ⟨d,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨pre,post,eq,_⟩ := List.lookup_eq_some_iff.mp ok
  exact ⟨d,by simp [eq],rfl⟩

theorem agree_sound {docs : Documents} (ok : agree docs = true) :
    FamilySame (den (fetch docs)) := by
  rcases Bool.or_eq_true_iff.mp ok with left | right
  · left
    intro i g hit
    obtain ⟨d,mem,rfl⟩ := retrieved hit
    obtain ⟨fix,no⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp left _ mem)
    refine ⟨?_,fun h => ?_⟩
    · change unchanged d = true at fix
      clear mem hit no
      induction d using FiniteGraph.induction with
      | each xs => exact (fixed_iff xs).mp fix
    · change (!headerless d) = true at no
      simp [(headerless_iff _).mpr h] at no
  · right
    intro i g hit
    obtain ⟨d,mem,rfl⟩ := retrieved hit
    have no : absent d = true := List.all_eq_true.mp right _ mem
    clear mem hit
    induction d using FiniteGraph.induction with
    | each xs => exact (noType_iff xs).mp no

/-- A blocked root admits no CP 2 analysis in either reading. This
also handles headerless roots that contain list type assertions. -/
def agreeAt (docs : Documents) (start : WfIri) : Bool :=
  agree docs || (fetch docs start).any (blocked (fetch docs))

theorem agreeAt_sound {docs : Documents} {start : WfIri} (ok : agreeAt docs start = true)
    {Id : Type} (F : Index Id) (root : Id) (doc : Id → StructuralOntology) :
    Populated .anyObject F (den (fetch docs)) start root doc ↔
      F.Populated (den (fetch docs)) start root doc := by
  rcases Bool.or_eq_true_iff.mp ok with good | bad
  · exact populated_of_family F (agree_sound good)
  · simp only [Option.any_eq_true] at bad
    obtain ⟨g,found,hit⟩ := bad
    have no : ¬ F.Analyzed (den (fetch docs)) start root := by
      intro a
      have eq := a.root_graph
      rw [den,found,Option.map_some] at eq
      exact blocked_no_analysis hit (Option.some.inj eq).symm a
    exact ⟨fun h => (no h.1).elim,fun h => (no h.toAnalyzed).elim⟩

/-- Consequently the Table 5 choice leaves every checker input
condition unchanged, for any document identity and datatype map. -/
theorem document_eq {Id V : Type} {docs : Documents} (d : RdfInput Id)
    (D : DS.DatatypeMap V) (source : d.fetch = den (fetch docs))
    (ok : agreeAt docs d.start = true) :
    document .anyObject d D = d.document D := by
  apply FirstReading.document_eq
  intro F root doc
  rw [source]
  exact agreeAt_sound ok F root doc

#print axioms document_eq
#print axioms agree_sound
#print axioms agreeAt_sound
end L4Factoidal.OWL.Mapping.FirstCheck
