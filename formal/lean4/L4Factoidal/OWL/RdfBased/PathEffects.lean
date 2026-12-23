/-
Finite consequences of OWL 2 RDF-Based Semantics, Tables 5.6,
5.8 and 5.12–5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The destination path stores its most recent step first. Only
activated restrictions justify edges to the chosen resources.
This module inspects the last one or two steps of a supplied path.
-/
import L4Factoidal.OWL.RdfBased.EdgeClauses

namespace L4Factoidal.OWL.RdfBased.PathEffects
open L4Factoidal.RDF RL RestrictionIndex ClauseCheck EdgeClauses

variable {xs : List Triple} {i : RDF.Interp} {p : Parameters i}
  {a : BnodeAssignment i.idom}

/-- Reverse the edge, widen it by an asserted subproperty inclusion,
then reverse again to apply a restriction in the original direction. -/
private def throughInverse (xs : List Triple) (rs : List Step) (w z : Path) (q : Term) :
    Clauses :=
  xs.flatMap fun t =>
    if t.p = rdfsSubPropertyOf ∧ inverse xs q t.s.toTerm = true then
      rs.flatMap fun r => if inverse xs t.o r.role then [along w z r] else []
    else []

private def transitive (xs : List Triple) (q : Term) : Bool :=
  xs.any fun t => t.s.toTerm == q && t.p == rdfType && t.o == .iri owlTransitiveProperty

/-- For two edges in succession, transitivity can supply a direct
edge. Functionality on the way back can identify the last target
with the source of the first edge. -/
private def adjacent (xs : List Triple) (rs : List Step) (r : Step) : Path → Clauses
  | [] => []
  | s :: rest =>
    if s ∈ rs then
      whenActive rest s (whenActive (s :: rest) r (
        (if r.role = s.role ∧ transitive xs r.role = true then
          effects xs rest (r :: s :: rest) r.role else []) ++
        (if inverse xs s.role r.role = true ∧ shared xs r.role r.role = true then
          target xs (s :: rest) rest r else [])))
    else []

/-- Each step used to justify an edge must be present in the index.
An arbitrary path prefix simply denotes a resource. -/
def clauses (xs : List Triple) (w : Path) : Clauses :=
  let rs := steps xs
  match w with
  | [] => []
  | r :: tail =>
    if r ∈ rs then
      whenActive tail r (throughInverse xs rs tail (r :: tail) r.role) ++ adjacent xs rs r tail
    else []

variable (h : SemanticTables i p) (holds : GraphDen.HoldsAll i a (.ofList xs))
  {x : i.idom} {w z : Path} {r : Step}

include holds in
private theorem transitive_sound {q : Term} (ok : transitive xs q = true) :
    icext i (denotTerm i a q) (i.iIri owlTransitiveProperty) := by
  simp only [transitive,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨s,b,c⟩,hit,⟨rfl,rfl⟩,rfl⟩ := ok
  cases s <;> exact holds _ hit

include h holds

private theorem throughInverse_sound {q : Term}
    (edge : i.iext (denotTerm i a q) (atPath i a x w) (atPath i a x z)) :
    ∀ c ∈ throughInverse xs (steps xs) w z q, TrueAt (valuation i a x) c := by
  intro c mem
  obtain ⟨⟨u,b,v⟩,hit,part⟩ := List.mem_flatMap.mp mem
  split at part
  · rename_i ok
    obtain ⟨pred,back⟩ := ok
    change b = rdfsSubPropertyOf at pred
    subst b
    have inc : i.iext (i.iIri rdfsSubPropertyOf) (denotTerm i a u.toTerm) (denotTerm i a v) := by
      cases u <;> exact holds _ hit
    have rev := inverse_sound h holds back edge
    have wide := ((h.relations.subPropertyOf _ _).mp inc).2.2 _ _ rev
    obtain ⟨s,hs,found⟩ := List.mem_flatMap.mp part
    split at found
    · rename_i forward
      obtain rfl := List.mem_singleton.mp found
      exact along_sound h holds hs (inverse_sound h holds forward wide)
    · contradiction
  · contradiction

private theorem adjacent_sound (mem : r ∈ steps xs) :
    ∀ c ∈ adjacent xs (steps xs) r w, TrueAt (valuation i a x) c := by
  cases w with
  | nil => simp [adjacent]
  | cons s rest =>
    rw [adjacent]
    split
    · rename_i hs
      apply whenActive_sound
      intro activeS
      apply whenActive_sound
      intro activeR c hc
      have first := (witness h holds hs activeS).1
      have second := (witness h holds mem activeR).1
      rcases List.mem_append.mp hc with path | back
      · split at path
        · rename_i ok
          rw [← ok.1] at first
          have trans := ((h.properties.transitive _).mp (transitive_sound holds ok.2)).2
          exact effects_sound h holds (trans _ _ _ first second) c path
        · contradiction
      · split at back
        · rename_i ok
          have rev := inverse_sound h holds ok.1 first
          have eq := shared_sound h holds ok.2 second rev
          exact target_sound h holds mem activeR eq c back
        · contradiction
    · simp

theorem sound (x : i.idom) (w : Path) :
    ∀ c ∈ clauses xs w, TrueAt (valuation i a x) c := by
  cases w with
  | nil => simp [clauses]
  | cons r tail =>
    unfold clauses
    dsimp only
    split
    · rename_i mem
      intro c hc
      rcases List.mem_append.mp hc with edge | path
      · exact whenActive_sound
          (fun act => throughInverse_sound h holds (witness h holds mem act).1) c edge
      · exact adjacent_sound h holds mem c path
    · simp

#print axioms throughInverse_sound
#print axioms adjacent_sound
#print axioms sound
end L4Factoidal.OWL.RdfBased.PathEffects
