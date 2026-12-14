/-
Finite client for OWL 2 Mapping to RDF Graphs, second edition, §3.1.1.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

The caller supplies retrieval and RDF parsing results. A successful
expansion witnesses an exhaustive run of the separate Includes relation.
-/
import L4Factoidal.OWL.MappingFreshCheck
import L4Factoidal.OWL.MappingPresentation

namespace L4Factoidal.OWL.Mapping.Include
open L4Factoidal.RDF

def den (fetch : WfIri → Option (List Triple)) : WfIri → Option GraphDen :=
  fun i => (fetch i).map GraphDen.ofList

private def visited : List (Subject × WfIri) → Seen
  | [] => fun _ _ => False
  | (x,i) :: rest => mark (visited rest) x i

private theorem visited_iff (pairs : List (Subject × WfIri)) (x : Subject) (i : WfIri) :
    visited pairs x i ↔ (x,i) ∈ pairs := by
  induction pairs with
  | nil => simp [visited]
  | cons p ps ih =>
    obtain ⟨y,j⟩ := p
    simp [visited, mark, ih, or_comm, eq_comm]

private def candidate (xs : List Triple) (pairs : List (Subject × WfIri)) :
    Triple → Option (Subject × WfIri)
  | ⟨x,p,.iri i⟩ =>
    if p = owlImports ∧ (⟨x,rdfType,.iri owlOntology⟩ : Triple) ∈ xs ∧ (x,i) ∉ pairs then
      some (x,i) else none
  | _ => none

private theorem candidate_iff (xs : List Triple) (pairs : List (Subject × WfIri))
    (t : Triple) (x : Subject) (i : WfIri) :
    candidate xs pairs t = some (x,i) ↔
    t = ⟨x,owlImports,.iri i⟩ ∧ (⟨x,rdfType,.iri owlOntology⟩ : Triple) ∈ xs ∧
      ¬ visited pairs x i := by
  obtain ⟨s,p,o⟩ := t
  cases o <;> simp [candidate, visited_iff]
  grind

private theorem terminal (xs : List Triple) (pairs : List (Subject × WfIri))
    (stop : xs.findSome? (candidate xs pairs) = none) :
    ∀ x i, Request (.ofList xs) x i → visited pairs x i := by
  intro x i req
  rw [visited_iff]
  apply Decidable.byContradiction
  intro new
  have matchEdge := (candidate_iff xs pairs ⟨x,owlImports,.iri i⟩ x i).mpr
    ⟨rfl, req.1, mt (visited_iff ..).mp new⟩
  rw [List.findSome?_eq_none_iff.mp stop _ req.2] at matchEdge
  contradiction

private theorem next_pair (xs : List Triple) (pairs : List (Subject × WfIri))
    (x : Subject) (i : WfIri) (hit : xs.findSome? (candidate xs pairs) = some (x,i)) :
    Request (.ofList xs) x i ∧ ¬ visited pairs x i := by
  obtain ⟨pre,t,post,e,h,_⟩ := List.findSome?_eq_some_iff.mp hit
  obtain ⟨rfl,typed,new⟩ := (candidate_iff ..).mp h
  exact ⟨⟨typed, by simp [e]⟩, new⟩

-- Presence of any ontology type suffices. Header uniqueness is a
-- separate condition in §3.1.2 and is not tested on the fetched graph.
private def hasHeader (doc : List Triple) : Bool :=
  doc.any fun t => decide (t.p = rdfType ∧ t.o = .iri owlOntology)

private theorem hasHeader_iff (doc : List Triple) :
    hasHeader doc = true ↔ ∃ z, (⟨z,rdfType,.iri owlOntology⟩ : Triple) ∈ GraphDen.ofList doc := by
  simp only [hasHeader, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨z,p,o⟩,h,rfl,rfl⟩
    exact ⟨z,h⟩
  · exact fun ⟨z,h⟩ => ⟨⟨z,rdfType,.iri owlOntology⟩,h,rfl,rfl⟩

private def merge (xs copy : List Triple) (x : Subject) (i : WfIri) :=
  Presentation.canonical ((xs ++ copy).filter fun t => t != ⟨x,owlImports,.iri i⟩)

private theorem merge_den (xs copy : List Triple) (x : Subject) (i : WfIri) :
    GraphDen.ofList (merge xs copy x i) = included (.ofList xs) (.ofList copy) x i := by
  rw [merge, Presentation.den]
  apply GraphDen.ext
  intro t
  simp [or_and_right]

private def act (scope : String) (fetch : WfIri → Option (List Triple)) (xs : List Triple)
    (x : Subject) (i : WfIri) :
    {ys : List Triple // Action (den fetch) (.ofList xs) x i (.ofList ys)} :=
  match h : fetch i with
  | none => ⟨xs, .unresolved (by simp [den,h])⟩
  | some doc =>
    have found : den fetch i = some (.ofList doc) := by simp [den,h]
    if header : hasHeader doc then
      ⟨xs, .imported found ((hasHeader_iff doc).mp header)⟩
    else
      ⟨merge xs (freshCopy xs doc scope) x i, by
        rw [merge_den]
        exact .merged found (fun z hz => header ((hasHeader_iff doc).mpr ⟨z,hz⟩))
          (freshCopy_sound xs doc scope)⟩

private def walk (scope : String) (fetch : WfIri → Option (List Triple)) (fuel : Nat) (xs : List Triple)
    (pairs : List (Subject × WfIri)) :
    Option {ys : List Triple // Run (den fetch) (.ofList xs) (visited pairs) (.ofList ys)} :=
  match h : xs.findSome? (candidate xs pairs) with
  | none => some ⟨xs, .done (terminal xs pairs h)⟩
  | some (x,i) =>
    match fuel with
    | 0 => none
    | n + 1 =>
      let a := act scope fetch xs x i
      have pair := next_pair xs pairs x i h
      (walk scope fetch n a.val ((x,i) :: pairs)).map fun r =>
        ⟨r.val, .step pair.1 pair.2 a.property r.property⟩

/-- Requests follow the supplied enumeration until a merge, which
canonicalizes its output. The finite graph caller enumerates the input
canonically as well. Each distinct subject and target pair costs one
step, even on retrieval failure. With no fuel left, a terminal graph
still succeeds and a pending request returns none. -/
def expand (fetch : WfIri → Option (List Triple)) (fuel : Nat) (xs : List Triple)
    (scope : String := "") :
    Option {ys : List Triple // Includes (den fetch) (.ofList xs) (.ofList ys)} :=
  walk scope fetch fuel xs []

/-- A zero budget succeeds exactly on inputs with no applicable pair. -/
theorem expand_zero_iff (fetch : WfIri → Option (List Triple)) (xs : List Triple)
    (scope : String := "") :
    (expand fetch 0 xs scope).isSome = true ↔ ∀ x i, ¬ Request (.ofList xs) x i := by
  rw [expand, walk]
  split
  · rename_i stop
    exact ⟨fun _ => terminal xs [] stop, fun _ => rfl⟩
  · rename_i x i hit
    exact ⟨by intro falseEq; contradiction,
      fun absent => False.elim (absent x i (next_pair xs [] x i hit).1)⟩

private theorem walk_more (scope : String) (fetch : WfIri → Option (List Triple)) (fuel extra : Nat)
    (xs : List Triple) (pairs : List (Subject × WfIri))
    (ok : (walk scope fetch fuel xs pairs).isSome = true) :
    walk scope fetch (fuel + extra) xs pairs = walk scope fetch fuel xs pairs := by
  induction fuel generalizing xs pairs with
  | zero =>
    rw [walk] at ok
    conv => rhs; rw [walk]
    rw [walk]
    split at ok
    · rfl
    · contradiction
  | succ n ih =>
    rw [walk] at ok
    conv => rhs; rw [walk]
    rw [Nat.succ_add, walk]
    split at ok
    · rfl
    · simp only [Option.isSome_map] at ok
      simp only [ih _ _ ok]

/-- Increasing the budget cannot change a completed expansion. -/
theorem expand_more (fetch : WfIri → Option (List Triple)) (fuel extra : Nat)
    (xs : List Triple) (scope : String) (ok : (expand fetch fuel xs scope).isSome = true) :
    expand fetch (fuel + extra) xs scope = expand fetch fuel xs scope :=
  walk_more scope fetch fuel extra xs [] ok

#print axioms expand
#print axioms expand_zero_iff
#print axioms expand_more

end L4Factoidal.OWL.Mapping.Include
