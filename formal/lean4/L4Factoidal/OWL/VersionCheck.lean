/-
OWL 2 Structural Specification §§3.1, 3.4, second edition.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Ontologies

Two independent SHOULD conditions on a finite import closure. Keys
denote ontology identities. Repeated access to the same ontology does
not create another identity. Neither result is a DL syntax requirement.
-/
import L4Factoidal.OWL.FamilySyntax
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.VersionCheck
open Struct Struct.DL L4Factoidal.RDF

variable {Id : Type} {F : Family Id} {root : Id} {keys : List Id} {docs : Id → Ontology}

private def shared (a b : Ontology) : Bool :=
  a.iri.any fun i => b.iri == some i

private theorem shared_iff (a b : Ontology) :
    shared a b = true ↔ ∃ i, a.iri = some i ∧ b.iri = some i := by
  simp only [shared,Option.any_eq_true,beq_iff_eq]

private def pairs (keys : List Id) (test : Id → Id → Bool) : Bool :=
  keys.all fun i => keys.all fun j => test i j

private theorem pairs_iff {test : Id → Id → Bool} {P : Id → Id → Prop}
    (reach : ∀ i, i ∈ keys ↔ Imports.Closure F.edge root i)
    (spec : ∀ i ∈ keys, ∀ j ∈ keys, test i j = true ↔ P i j) :
    pairs keys test = true ↔ ∀ i j, Imports.Closure F.edge root i →
      Imports.Closure F.edge root j → P i j := by
  simp only [pairs,List.all_eq_true]
  constructor
  · intro h i j ri rj
    have hi := (reach i).mpr ri
    have hj := (reach j).mpr rj
    exact (spec i hi j hj).mp (h i hi j hj)
  · intro h i hi j hj
    exact (spec i hi j hj).mpr (h i j ((reach i).mp hi) ((reach j).mp hj))

/-- §3.1. Anonymous ontologies impose no naming constraint. -/
def unique [DecidableEq Id] (keys : List Id) (docs : Id → Ontology) : Bool :=
  pairs keys fun i j => decide (shared (docs i) (docs j) = true →
    (docs i).versionIri = (docs j).versionIri → i = j)

theorem unique_iff [DecidableEq Id]
    (reach : ∀ i, i ∈ keys ↔ Imports.Closure F.edge root i)
    (source : ∀ i ∈ keys, (docs i).written = F.doc i) :
    unique keys docs = true ↔ F.UniqueNames root := by
  unfold unique Family.UniqueNames
  refine pairs_iff reach ?_
  intro i hi j hj
  rw [← source i hi,← source j hj,decide_eq_true_eq,shared_iff]
  simp only [Ontology.written,exists_imp,and_imp]

private def targets (b : Ontology) : Annotation → Bool
  | .mk _ p (.iri i) =>
    p.val == Profiles.nsOwl ++ "incompatibleWith" && (b.iri == some i || b.versionIri == some i)
  | .mk _ _ (.lit _) | .mk _ _ (.anon _) => false

private def conflict (a b : Ontology) : Bool :=
  (shared a b && a.versionIri != b.versionIri) || a.annotations.any (targets b)

private theorem conflict_iff (a b : Ontology) :
    conflict a b = true ↔ ConflictingVersions a.written b.written := by
  simp only [conflict,ConflictingVersions,Ontology.written,Bool.or_eq_true,
    Bool.and_eq_true,shared_iff,bne_iff_ne,List.any_eq_true]
  apply or_congr
  · constructor
    · rintro ⟨⟨i,x,y⟩,diff⟩
      exact ⟨i,x,y,diff⟩
    · rintro ⟨i,x,y,diff⟩
      exact ⟨⟨i,x,y⟩,diff⟩
  · constructor
    · rintro ⟨⟨anns,p,v⟩,mem,ok⟩
      cases v <;> simp [targets] at ok
      exact ⟨anns,p,_,mem,ok⟩
    · rintro ⟨anns,p,i,mem,ok⟩
      exact ⟨_,mem,by simpa [targets] using ok⟩

/-- §3.4. Check every ordered pair, including self-reference. -/
def compatible (keys : List Id) (docs : Id → Ontology) : Bool :=
  pairs keys fun i j => !conflict (docs i) (docs j)

theorem compatible_iff
    (reach : ∀ i, i ∈ keys ↔ Imports.Closure F.edge root i)
    (source : ∀ i ∈ keys, (docs i).written = F.doc i) :
    compatible keys docs = true ↔ F.Compatible root := by
  unfold compatible Family.Compatible
  refine pairs_iff reach ?_
  intro i hi j hj
  rw [← source i hi,← source j hj,Bool.not_eq_true',← Bool.not_eq_true,conflict_iff]

#print axioms unique_iff
#print axioms compatible_iff
end L4Factoidal.OWL.VersionCheck
