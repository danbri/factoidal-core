/-
A finite selection of necessary membership conditions from Table 5.6.
Paths index resources chosen in an arbitrary interpretation. They are
neither fresh OWL individuals nor terms added to the premise graph.
A missing edge makes no assertion about its chosen target.
-/
import L4Factoidal.OWL.RdfBased.RestrictionIndex
import L4Factoidal.OWL.RdfBased.NominalClauses

namespace L4Factoidal.OWL.RdfBased.EdgeClauses
open L4Factoidal.RDF RL RestrictionIndex ClauseCheck

abbrev Path := List Step
abbrev Atom := Path × Term × Bool
abbrev Clauses := List (Clause Atom)

variable {xs : List Triple} {i : RDF.Interp} {p : Parameters i}
  {a : BnodeAssignment i.idom}

noncomputable def atPath (i : RDF.Interp) (a : BnodeAssignment i.idom)
    (x : i.idom) : Path → i.idom
  | [] => x
  | r :: w => ModalWitness.successor i (atPath i a x w) (denotTerm i a r.role)
      (denotTerm i a r.filler) r.positive

def valuation (i : RDF.Interp) (a : BnodeAssignment i.idom) (x : i.idom) (k : Atom) : Prop :=
  NominalClauses.value i a (atPath i a x k.1) k.2

/-- The guard for a universal is negative. Its failure, not its
membership, requires a counterexample to the universal condition. -/
def whenActive (w : Path) (r : Step) (cs : Clauses) : Clauses :=
  cs.map fun c => ((w,r.name,true),!r.positive) :: c

def Active (i : RDF.Interp) (a : BnodeAssignment i.idom) (x : i.idom)
    (w : Path) (r : Step) :=
  icext i (atPath i a x w) (denotTerm i a r.name) ↔ r.positive = true

theorem whenActive_sound {x : i.idom} {w : Path} {r : Step} {cs : Clauses}
    (sat : Active i a x w r → ∀ c ∈ cs, TrueAt (valuation i a x) c) :
    ∀ c ∈ whenActive w r cs, TrueAt (valuation i a x) c := by
  intro c mem
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  rw [ClauseMap.true_cons]
  by_cases hit : Active i a x w r
  · exact .inr (sat hit d hd)
  · left
    change icext i (atPath i a x w) (denotTerm i a r.name) ↔ (!r.positive) = true
    unfold Active at hit
    cases e : r.positive <;> simp [e] at hit ⊢ <;> exact hit

/-- Apply an existential or universal definition along one edge. -/
def along (w z : Path) (r : Step) : Clause Atom :=
  if r.positive then ClauseMap.implies (z,r.filler,true) (w,r.name,true)
  else ClauseMap.implies (w,r.name,true) (z,r.filler,true)

def effects (xs : List Triple) (w z : Path) (q : Term) : Clauses :=
  (steps xs).flatMap fun r =>
    (if sub xs q r.role then [along w z r] else []) ++
    (if inverse xs q r.role then [along z w r] else [])

/-- One successor may discharge several restrictions. Transfer all
conditions on the edge, even those in the reverse direction. -/
def target (xs : List Triple) (w z : Path) (r : Step) : Clauses :=
  [((z,r.filler,true),r.positive)] :: effects xs w z r.role

def branch (xs : List Triple) (w : Path) (r : Step) : Clauses :=
  whenActive w r (target xs w (r::w) r ++
    (steps xs).flatMap fun s =>
      if s ≠ r ∧ shared xs r.role s.role = true then
        whenActive w s (target xs w (r::w) s)
      else [])

variable (h : SemanticTables i p) (holds : GraphDen.HoldsAll i a (.ofList xs))
  {x : i.idom} {w z : Path} {r : Step}

include h holds

theorem witness (mem : r ∈ steps xs) (act : Active i a x w r) :
    i.iext (denotTerm i a r.role) (atPath i a x w) (atPath i a x (r::w)) ∧
    (icext i (atPath i a x (r::w)) (denotTerm i a r.filler) ↔ r.positive = true) := by
  obtain ⟨onP,fill⟩ := steps_sound holds mem
  unfold Active at act
  rw [atPath]
  cases e : r.positive
  · simp [e] at fill act
    obtain ⟨edge,miss⟩ := ModalWitness.not_all_edge h onP fill act
    exact ⟨edge,iff_of_false miss Bool.false_ne_true⟩
  · simp [e] at fill act
    obtain ⟨edge,hit⟩ := ModalWitness.some_edge h onP fill act
    exact ⟨edge,iff_of_true hit rfl⟩

theorem along_sound (mem : r ∈ steps xs)
    (edge : i.iext (denotTerm i a r.role) (atPath i a x w) (atPath i a x z)) :
    TrueAt (valuation i a x) (along w z r) := by
  obtain ⟨onP,fill⟩ := steps_sound holds mem
  unfold along
  split
  · rename_i e
    rw [if_pos e] at fill
    exact ClauseMap.implies_sound _ (ModalWitness.edge_some h onP fill edge)
  · rename_i e
    rw [if_neg e] at fill
    exact ClauseMap.implies_sound _ (ModalWitness.edge_all h onP fill edge)

theorem effects_sound {q : Term}
    (edge : i.iext (denotTerm i a q) (atPath i a x w) (atPath i a x z)) :
    ∀ c ∈ effects xs w z q, TrueAt (valuation i a x) c := by
  intro c mem
  obtain ⟨r,hr,part⟩ := List.mem_flatMap.mp mem
  rcases List.mem_append.mp part with fwd | rev
  · split at fwd
    · rename_i ok
      obtain rfl := List.mem_singleton.mp fwd
      apply along_sound h holds hr
      rcases sub_sound holds ok with eq | subP
      · rw [← eq]
        exact edge
      · exact ((h.relations.subPropertyOf _ _).mp subP).2.2 _ _ edge
    · contradiction
  · split at rev
    · rename_i ok
      obtain rfl := List.mem_singleton.mp rev
      exact along_sound h holds hr (inverse_sound h holds ok edge)
    · contradiction

theorem target_sound (mem : r ∈ steps xs) (act : Active i a x w r)
    (eq : atPath i a x (r::w) = atPath i a x z) :
    ∀ c ∈ target xs w z r, TrueAt (valuation i a x) c := by
  obtain ⟨edge,val⟩ := witness h holds mem act
  rw [eq] at edge val
  intro c hc
  rcases List.mem_cons.mp hc with rfl | rest
  · exact ⟨_,List.mem_cons_self,val⟩
  · exact effects_sound h holds edge c rest

theorem branch_sound (mem : r ∈ steps xs) :
    ∀ c ∈ branch xs w r, TrueAt (valuation i a x) c := by
  apply whenActive_sound
  intro act c hc
  rcases List.mem_append.mp hc with main | siblings
  · exact target_sound h holds mem act rfl c main
  obtain ⟨s,hs,part⟩ := List.mem_flatMap.mp siblings
  split at part
  · rename_i ok
    refine whenActive_sound (fun active => target_sound h holds hs active ?_) c part
    exact (shared_sound h holds ok.2 (witness h holds mem act).1 (witness h holds hs active).1).symm
  · contradiction

#print axioms whenActive_sound
#print axioms witness
#print axioms along_sound
#print axioms effects_sound
#print axioms target_sound
#print axioms branch_sound
end L4Factoidal.OWL.RdfBased.EdgeClauses
