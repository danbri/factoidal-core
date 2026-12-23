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

/-- Only the first binding for each access IRI contributes a retrieved graph. -/
private def every (docs : Documents) (test : FiniteGraph → Bool) : Bool :=
  docs.all fun p => (fetch docs p.1).all test

private theorem every_iff (docs : Documents) (test : FiniteGraph → Bool)
    (P : GraphDen → Prop) (spec : ∀ d, test d = true ↔ P d.denote) :
    every docs test = true ↔ ∀ i g, den (fetch docs) i = some g → P g := by
  simp only [every,List.all_eq_true,Option.all_eq_true]
  constructor
  · intro all i g hit
    obtain ⟨d,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨pre,post,eq,_⟩ := List.lookup_eq_some_iff.mp ok
    exact (spec d).mp (all (i,d) (by simp [eq]) d ok)
  · rintro all ⟨i,_⟩ _ d ok
    exact (spec d).mpr (all i d.denote (Option.map_eq_some_iff.mpr ⟨d,ok,rfl⟩))

def agree (docs : Documents) : Bool :=
  every docs (fun g => unchanged g && !headerless g) || every docs absent

theorem agree_iff (docs : Documents) :
    agree docs = true ↔ FamilySame (den (fetch docs)) := by
  rw [agree,Bool.or_eq_true,FamilySame]
  apply or_congr
  · refine every_iff docs _ (fun g => RedundantListTypes.clean g = g ∧ ¬ Include.Headerless g) ?_
    intro d
    simp only [Bool.and_eq_true,Bool.not_eq_true', ← Bool.not_eq_true,headerless_iff]
    apply and_congr_left'
    induction d using FiniteGraph.induction with
    | each xs => exact fixed_iff xs
  · refine every_iff docs _ NoListType ?_
    intro d
    induction d using FiniteGraph.induction with
    | each xs => exact noType_iff xs

theorem agree_sound {docs : Documents} (ok : agree docs = true) :
    FamilySame (den (fetch docs)) := (agree_iff docs).mp ok

/-- A blocked root admits no CP 2 analysis in either reading. This
also handles headerless roots that contain list type assertions. -/
def agreeAt (docs : Documents) (start : WfIri) : Bool :=
  agree docs || (fetch docs start).any (blocked (fetch docs))

theorem agreeAt_congr {xs ys : Documents} (same : den (fetch xs) = den (fetch ys))
    (start : WfIri) : agreeAt xs start = agreeAt ys start := by
  have eq : fetch xs = fetch ys := by
    funext i
    exact (Option.map_inj_right (f := FiniteGraph.denote) (fun _ _ => FiniteGraph.ext)).mp
      (congrFun same i)
  have test : agree xs = agree ys := by
    rw [Bool.eq_iff_iff,agree_iff,agree_iff,same]
  rw [agreeAt,agreeAt,test,eq]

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
#print axioms agree_iff
#print axioms agreeAt_congr
#print axioms agree_sound
#print axioms agreeAt_sound
end L4Factoidal.OWL.Mapping.FirstCheck
