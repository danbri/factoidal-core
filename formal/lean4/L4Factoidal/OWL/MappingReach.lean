/-
OWL 2 Structural Specification §§3.4, 3.6, CP 1–2 and CP 5.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

Finite traversal for a client using document IRIs as keys. The client
supplies the adjacency lists and separately validates the retrieval and
header of every reachable document. A budget limits this implementation
only. Success certifies the entire closure of the supplied relation.
-/
import L4Factoidal.OWL.StructuralSpec

namespace L4Factoidal.OWL.Mapping.Reach
open L4Factoidal.RDF Struct.Imports

/-- Positive transitive closure when xs enumerates the import closure. -/
def positive (edges : WfIri → List WfIri) (xs : List WfIri) : List WfIri :=
  (xs.flatMap edges).eraseDups

variable {edges : WfIri → List WfIri} {xs : List WfIri} {root : WfIri}

theorem positive_iff
    (h : ∀ i, i ∈ xs ↔ Closure (fun x y => y ∈ edges x) root i) (i : WfIri) :
    i ∈ positive edges xs ↔ ∃ q, Closure (fun x y => y ∈ edges x) root q ∧ i ∈ edges q := by
  simp only [positive, List.mem_eraseDups, List.mem_flatMap, h]

-- The root and every edge leaving a processed document are accounted
-- for by either a processed document or an outstanding request.
private structure Valid (edges : WfIri → List WfIri) (root : WfIri)
    (seen todo : List WfIri) : Prop where
  base : root ∈ seen ∨ root ∈ todo
  closed : ∀ x ∈ seen, ∀ i ∈ edges x, i ∈ seen ∨ i ∈ todo
  sound : ∀ i, i ∈ seen ∨ i ∈ todo → Closure (fun x y => y ∈ edges x) root i
  unique : seen.Nodup
  fresh : ∀ i ∈ todo, i ∉ seen

private theorem start (edges : WfIri → List WfIri) (root : WfIri) :
    Valid edges root [] [root] := by
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  intro i hi
  simp only [List.not_mem_nil, false_or, List.mem_singleton] at hi
  subst i
  exact .self

private def pending (edges : WfIri → List WfIri) (x : WfIri) (seen todo : List WfIri) :=
  (todo.filter fun i => i ≠ x) ++
    ((edges x).eraseDups.filter fun i => i ∉ x :: seen ∧ i ∉ todo)

variable {seen todo : List WfIri} {x : WfIri}

private theorem Valid.step (v : Valid edges root seen (x :: todo)) :
    Valid edges root (x :: seen) (pending edges x seen todo) := by
  have known (i : WfIri) : i ∈ x :: seen ∨ i ∈ pending edges x seen todo ↔
      (i ∈ seen ∨ i ∈ x :: todo) ∨ i ∈ edges x := by
    simp only [pending, List.mem_filter, List.mem_eraseDups, List.mem_append, decide_eq_true_eq,
      List.mem_cons]
    grind
  refine ⟨(known _).mpr (.inl v.base), ?_, ?_, ?_, ?_⟩
  · intro y hy i hi
    apply (known i).mpr
    rcases List.mem_cons.mp hy with rfl | h
    · exact .inr hi
    · exact .inl (v.closed y h i hi)
  · intro i hi
    rcases (known i).mp hi with old | edge
    · exact v.sound _ old
    · exact .step (v.sound x (.inr (by simp))) edge
  · exact List.nodup_cons.mpr ⟨v.fresh x (by simp),v.unique⟩
  · intro i hi
    rcases List.mem_append.mp hi with old | new
    · obtain ⟨mem,ne⟩ := List.mem_filter.mp old
      simp only [decide_eq_true_eq] at ne
      exact fun e => (List.mem_cons.mp e).elim ne
        (v.fresh i (List.mem_cons_of_mem _ mem))
    · exact (of_decide_eq_true (List.mem_filter.mp new).2).1

private theorem Valid.finish (v : Valid edges root seen []) :
    ∀ i, i ∈ seen.reverse ↔ Closure (fun x y => y ∈ edges x) root i := by
  have all := least (S := fun i => i ∈ seen) (edge := fun x y => y ∈ edges x)
    (root := root) (by simpa using v.base)
    (fun x i hx hi => by simpa using v.closed x hx i hi)
  intro i
  rw [List.mem_reverse]
  exact ⟨fun hi => v.sound i (.inl hi), all i⟩

private def walk (edges : WfIri → List WfIri) (root : WfIri) :
    Nat → (seen todo : List WfIri) → Valid edges root seen todo →
    Option {xs : List WfIri // ∀ i, i ∈ xs ↔ Closure (fun x y => y ∈ edges x) root i}
  | _, seen, [], v => some ⟨seen.reverse,v.finish⟩
  | 0, _, _ :: _, _ => none
  | n + 1, seen, x :: todo, v =>
    walk edges root n (x :: seen) (pending edges x seen todo) v.step

/-- One unit of fuel per distinct document IRI, including the root.
An outstanding request at exhaustion causes failure. -/
def closure (edges : WfIri → List WfIri) (fuel : Nat) (root : WfIri) :
    Option {xs : List WfIri // ∀ i, i ∈ xs ↔ Closure (fun x y => y ∈ edges x) root i} :=
  walk edges root fuel [] [root] (start edges root)

private theorem walk_iff (v : Valid edges root seen todo) (fuel : Nat) :
    (walk edges root fuel seen todo v).isSome ↔
      ∃ names : List WfIri, names.length ≤ seen.length + fuel ∧
        ∀ i, Closure (fun x y => y ∈ edges x) root i → i ∈ names := by
  induction fuel generalizing seen todo with
  | zero =>
    cases todo with
    | nil =>
      refine ⟨fun _ => ⟨seen.reverse,by simp,fun i => (v.finish i).mpr⟩,fun _ => rfl⟩
    | cons x rest =>
      refine ⟨by simp [walk], ?_⟩
      rintro ⟨names,small,cover⟩
      have sub : x :: seen ⊆ names := fun i hi => cover i (v.step.sound i (.inl hi))
      have bound := v.step.unique.length_le_of_subset sub
      simp only [List.length_cons] at bound
      omega
  | succ n ih =>
    cases todo with
    | nil =>
      refine ⟨fun _ => ⟨seen.reverse,by simp,fun i => (v.finish i).mpr⟩,fun _ => rfl⟩
    | cons x rest =>
      rw [walk, ih v.step]
      simp only [List.length_cons, Nat.add_succ, Nat.succ_add]

/-- The exact budget criterion. Repeated edges, multiple paths to the
same document and cycles do not require additional fuel. -/
theorem closure_iff (edges : WfIri → List WfIri) (fuel : Nat) (root : WfIri) :
    (closure edges fuel root).isSome ↔
      ∃ names : List WfIri, names.length ≤ fuel ∧
        ∀ i, Closure (fun x y => y ∈ edges x) root i → i ∈ names := by
  simpa only [closure, List.length_nil, Nat.zero_add] using walk_iff (start edges root) fuel

#print axioms positive_iff
#print axioms closure_iff

end L4Factoidal.OWL.Mapping.Reach
