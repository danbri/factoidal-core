/-
Finite client for OWL 2 Mapping to RDF Graphs §3.2.5, Tables 16–17.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

The caller checks the proposed production and required triples.
This step chooses the annotation source and enforces global priority.
-/
import L4Factoidal.OWL.MappingPriorityCheck

namespace L4Factoidal.OWL.Mapping.Match
open L4Factoidal.RDF Struct Struct.Structural

structure Choice (s : ANN.Rows) (xs : List Triple) (m : Axioms.Pattern) where
  source : Option Subject
  extra : List Triple
  via : Axioms.Via (.ofList xs) m.row.main m.direct source
  eq : GraphDen.ofList extra = ({m with source := source} : Axioms.Pattern).extra
  priority : ({m with source := source} : Axioms.Pattern).annotated s.den.ann ∨ quiet s xs = true

private theorem noExtra : GraphDen.ofList [] = ∅ := GraphDen.ext fun _ => by simp

private theorem directANN (s : ANN.Rows) (x : Subject) (h : (s.onNode x).isEmpty = false) :
    ∃ a, s.den.ann x a := by
  cases e : s.onNode x with
  | nil => simp [e] at h
  | cons a tail =>
    exact ⟨annotationId a, a, by simp [members, e], rfl⟩

/-- An explicit frame takes priority even when its ANN set is empty.
When several frames match, select the least blank node identifier to
avoid dependence on the order of triples. This tie-break belongs to
the reader. The specification permits any matching frame. -/
def choose (s : ANN.Rows) (xs : List Triple) (m : Axioms.Pattern) : Option (Choice s xs m) :=
  have same (u : Option Subject) : ({m with source := u} : Axioms.Pattern).direct = m.direct := rfl
  match hd : m.direct with
  | some x =>
    if ok : (s.onNode x).isEmpty = false ∨ quiet s xs = true then
      some ⟨some x, [], by simp [Axioms.Via, hd],
        by simp only [Axioms.Pattern.extra, same, hd, noExtra], by
          simp only [Axioms.Pattern.annotated, same, hd]
          exact ok.imp_left (directANN s x)⟩
    else none
  | none =>
    match hb : (reifiers xs owlAxiom m.row.main).minOn? id with
    | some b =>
      some ⟨some (.bnode b), frameList owlAxiom b m.row.main, by
        rw [hd, Axioms.Via]
        exact .inl ⟨b, (mem_reifiers_iff ..).mp (List.minOn?_mem hb), rfl⟩,
        by simp only [Axioms.Pattern.extra, same, hd, ofList_frameList],
        by simp [Axioms.Pattern.annotated, same, hd]⟩
    | none =>
      if ok : quiet s xs = true then
        some ⟨none, [], by
          rw [hd, Axioms.Via]
          exact .inr ⟨quiet_no_frame ok _, rfl⟩,
          by simp only [Axioms.Pattern.extra, same, hd, noExtra], .inr ok⟩
      else none

#print axioms choose

end L4Factoidal.OWL.Mapping.Match
