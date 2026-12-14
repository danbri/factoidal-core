/-
An executable Table 10 client. Each iteration removes at least the
main triple. Every occurrence of a matched triple is removed and a
nested annotation is built only after its children have been collected.
-/
import L4Factoidal.OWL.MappingAnnotations
import L4Factoidal.OWL.MappingReificationCheck

namespace L4Factoidal.OWL.Mapping.ANN
open L4Factoidal.RDF Struct Struct.Structural

structure Rows where
  rest : List Triple
  entries : List (Subject × Annotation) := []

def Rows.onNode (r : Rows) (x : Subject) : List Annotation :=
  (r.entries.filter (fun a => a.1 == x)).map Prod.snd

def Rows.den (r : Rows) : State :=
  ⟨.ofList r.rest, fun x => images annotationId (r.onNode x)⟩

private theorem nil_anns : images annotationId [] = fun _ => False := by
  funext a
  simp [images, image, members]

theorem Rows.start (xs : List Triple) :
    Rows.den ⟨xs, []⟩ = ANN.start (.ofList xs) := by
  simp [den, onNode, ANN.start, nil_anns]

private def links (t : Triple) : Option BNodeId → List Triple
  | none => [t]
  | some b => t :: frameList owlAnnotation b t

private theorem mem_links (t u : Triple) (n : Option BNodeId) :
    u ∈ links t n ↔ u ∈ (Pattern.mk t n).triples := by
  cases n with
  | none => simp [links, Pattern.triples]
  | some b =>
    simp only [links, List.mem_cons, Pattern.triples, GraphDen.mem_union, GraphDen.mem_singleton,
      ← ofList_frameList, GraphDen.mem_ofList]

private def isolated (xs : List Triple) (t : Triple) (b : BNodeId) : Bool :=
  xs.all fun u => !(u.s == .bnode b || u.o == .bnode b) || (links t (some b)).contains u

private theorem isolated_iff (xs : List Triple) (t : Triple) (b : BNodeId) :
    isolated xs t b = true ↔
      ∀ u ∈ GraphDen.ofList xs, Occurs b u → u ∈ (Pattern.mk t (some b)).triples := by
  simp only [isolated, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_iff_mem, mem_links, GraphDen.mem_ofList, Occurs]
  simp only [← Bool.not_eq_true, Bool.or_eq_true, beq_iff_eq, Classical.or_iff_not_imp_left,
    Classical.not_not]

private def nodes (xs : List Triple) (t : Triple) : List (Option BNodeId) :=
  let bs := reifiers xs owlAnnotation t
  if bs.isEmpty then [none] else (bs.filter (isolated xs t)).map some

private theorem mem_nodes (xs : List Triple) (t : Triple) (n : Option BNodeId) :
    n ∈ nodes xs t ↔ Available (.ofList xs) ⟨t, n⟩ := by
  cases n with
  | none =>
    simp only [Available, ← mem_reifiers_iff, nodes]
    cases reifiers xs owlAnnotation t <;> simp
  | some b =>
    simp only [Available, ← mem_reifiers_iff, ← isolated_iff, nodes]
    cases reifiers xs owlAnnotation t <;> simp

private def findAt (ap : WfIri → Bool) (xs : List Triple) (t : Triple) :
    Option (Pattern × AnnValue) :=
  if ap t.p then
    (value t.o).bind fun v => (nodes xs t).head?.map fun n => (⟨t, n⟩, v)
  else none

def choose (ap : WfIri → Bool) (xs : List Triple) :=
  xs.findSome? (findAt ap xs)

variable {ap : WfIri → Bool} {xs : List Triple} {m : Pattern} {v : AnnValue}

theorem chosen (h : choose ap xs = some (m, v)) :
    Matches (fun p => ap p = true) (.ofList xs) m v := by
  obtain ⟨pre, t, post, e, ok, _⟩ := List.findSome?_eq_some_iff.mp h
  have ht : t ∈ xs := by simp [e]
  unfold findAt at ok
  split at ok
  · rename_i ha
    obtain ⟨w, hval, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨n, hn, eq⟩ := Option.map_eq_some_iff.mp more
    cases eq
    exact ⟨ht, ha, hval, (mem_nodes ..).mp (List.mem_of_mem_head? hn)⟩
  · contradiction

theorem none_iff (ap : WfIri → Bool) (xs : List Triple) :
    choose ap xs = none ↔ Exhausted (fun p => ap p = true) (.ofList xs) := by
  constructor
  · rintro h ⟨t, n⟩ v ⟨ht, hp, hv, ok⟩
    have hn := (mem_nodes xs t n).mpr ok
    have hh := List.findSome?_eq_none_iff.mp h t ht
    change ap t.p = true at hp
    change value t.o = some v at hv
    simp only [findAt, hp, if_true, hv, Option.bind_some] at hh
    cases nodes xs t <;> simp_all
  · intro stop
    cases e : choose ap xs with
    | none => rfl
    | some p => exact False.elim (stop p.1 p.2 (chosen e))

private def children (r : Rows) (m : Pattern) : List Annotation :=
  match m.node with
  | none => []
  | some b => r.onNode (.bnode b)

def consume (r : Rows) (m : Pattern) (v : AnnValue) : Rows :=
  ⟨r.rest.filter (fun u => !(links m.main m.node).contains u),
   (m.main.s, .mk (children r m) m.main.p v) :: r.entries⟩

private theorem entries_iff (r : Rows) (x : Subject) (a : AnnotationId) :
    r.den.ann x a ↔ ∃ u, (x,u) ∈ r.entries ∧ annotationId u = a := by
  simp [Rows.den, Rows.onNode, images, image, members]

theorem consume_eq (r : Rows) (m : Pattern) (v : AnnValue) :
    (consume r m v).den = record r.den m v (children r m) := by
  have graph : (consume r m v).den.graph = (record r.den m v (children r m)).graph := by
    apply GraphDen.ext
    intro u
    change u ∈ List.filter _ r.rest ↔ u ∈ r.rest ∧ u ∉ m.triples
    simp only [List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem,
      mem_links]
  have ann : (consume r m v).den.ann = (record r.den m v (children r m)).ann := by
    funext x a
    apply propext
    rw [entries_iff]
    simp only [record, entries_iff, consume, List.mem_cons, Prod.mk.injEq]
    simp [or_and_right, exists_or, eq_comm, and_assoc]
  exact congr (congrArg State.mk graph) ann

theorem step (r : Rows) (h : choose ap r.rest = some (m, v)) :
    Step (fun p => ap p = true) r.den (consume r m v).den := by
  rw [consume_eq]
  apply Step.take (chosen h)
  cases e : m.node with
  | none => simp [Children, children, e, nil_anns]
  | some b => simp [Children, children, e, Rows.den]

private theorem smaller (r : Rows) (h : choose ap r.rest = some (m, v)) :
    (consume r m v).rest.length < r.rest.length := by
  have sub : (consume r m v).rest.Sublist r.rest := List.filter_sublist
  apply Nat.lt_of_le_of_ne sub.length_le
  intro eq
  have same := sub.eq_of_length eq
  have removed := (step r h).removes
  obtain ⟨u, hu, no⟩ := removed.2
  exact no (show u ∈ (consume r m v).rest from same.symm ▸ (show u ∈ r.rest from hu))

def loop (ap : WfIri → Bool) : Nat → Rows → Rows
  | 0, r => r
  | n+1, r =>
    match choose ap r.rest with
    | none => r
    | some (m, v) => loop ap n (consume r m v)

theorem loop_run (ap : WfIri → Bool) (n : Nat) (r : Rows) (bound : r.rest.length ≤ n) :
    Run (fun p => ap p = true) r.den (loop ap n r).den := by
  induction n generalizing r with
  | zero =>
    apply Run.done
    apply (none_iff ap r.rest).mp
    simp [choose, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)]
  | succ n ih =>
    rw [loop]
    cases h : choose ap r.rest with
    | none => exact .done ((none_iff ..).mp h)
    | some pair =>
      obtain ⟨m, v⟩ := pair
      exact .next (step r h) (ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (smaller r h) bound)))

def read (ap : WfIri → Bool) (xs : List Triple) : Rows := loop ap xs.length ⟨xs, []⟩

theorem read_run (ap : WfIri → Bool) (xs : List Triple) :
    Run (fun p => ap p = true) (start (.ofList xs)) (read ap xs).den := by
  rw [← Rows.start]
  exact loop_run ap xs.length _ (Nat.le_refl _)

#print axioms chosen
#print axioms none_iff
#print axioms read_run

end L4Factoidal.OWL.Mapping.ANN
