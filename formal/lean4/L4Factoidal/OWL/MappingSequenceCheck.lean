/-
OWL 2 Mapping to RDF Graphs §3, Table 3. Recover exactly the list
triples consumed by a single pattern. A surrounding rule separately
checks cross-list interference and removal from the current graph.
-/
import L4Factoidal.OWL.MappingSequence
import L4Factoidal.OWL.MappingListCheck

namespace L4Factoidal.OWL.Mapping.Match
open L4Factoidal.RDF

private def links : List BNodeId → List Term → List Triple
  | x :: xs, y :: ys =>
      ⟨.bnode x, rdfFirst, y⟩ ::
      ⟨.bnode x, rdfRest, (xs.head?.map Term.bnode).getD (.iri rdfNil)⟩ ::
      links xs ys
  | _, _ => []

private theorem footprint {g : GraphDen} {h : Term} {c : Collection}
    (p : ListPattern g h c) : ListFootprint h c (.ofList (links c.cells c.members)) := by
  induction p with
  | nil =>
    have empty : GraphDen.ofList [] = ∅ := GraphDen.ext fun _ => by simp
    rw [show links Collection.empty.cells Collection.empty.members = [] from rfl, empty]
    exact .nil
  | @cons x y next tail _ _ more fresh ih =>
    have exactTail := ListFootprint.cons x y ih fresh
    have same : GraphDen.ofList (links (x :: tail.cells) (y :: tail.members)) =
        ({⟨.bnode x, rdfFirst, y⟩} ∪ {⟨.bnode x, rdfRest, next⟩} ∪
          GraphDen.ofList (links tail.cells tail.members) : GraphDen) := by
      apply GraphDen.ext
      intro t
      simp only [links, GraphDen.mem_ofList, List.mem_cons,
        GraphDen.mem_union, GraphDen.mem_singleton, ← more.head_eq, or_assoc]
    rw [← same] at exactTail
    exact exactTail

/-- The sequence of values and an enumeration of its least graph. -/
def sequence (xs : List Triple) (h : Term) :
    Option (Σ ys : List Term, {ts : List Triple // Sequence h ys (.ofList ts)}) :=
  match e : ListCheck.read xs h with
  | none => none
  | some c => some ⟨c.members, links c.cells c.members, c.cells,
      footprint (ListCheck.read_iff.mp e).1⟩

private def decode {α : Type} (f : Term → Option α) (embed : α → Term)
    (inv : ∀ t y, f t = some y → embed y = t) :
    (ts : List Term) → Option {ys : List α // ys.map embed = ts}
  | [] => some ⟨[],rfl⟩
  | t :: ts =>
    match e : f t, decode f embed inv ts with
    | some y, some ys => some ⟨y :: ys.val, by simp [inv _ _ e, ys.property]⟩
    | _, _ => none

private def typed {α : Type} (f : Term → Option α) (embed : α → Term)
    (inv : ∀ t y, f t = some y → embed y = t) (xs : List Triple) (h : Term) :
    Option (Σ ys : List α, {ts : List Triple // Sequence h (ys.map embed) (.ofList ts)}) := do
  let ⟨ts, links⟩ ← sequence xs h
  let ys ← decode f embed inv ts
  return ⟨ys.val, links.val, by rw [ys.property]; exact links.property⟩

def subjects (xs : List Triple) (h : Term) :
    Option (Σ ys : List Subject, {ts : List Triple // Sequence h (ys.map Subject.toTerm) (.ofList ts)}) :=
  typed Term.toSubject? Subject.toTerm (by
    intro t y
    cases t <;> simp [Term.toSubject?] <;> rintro rfl <;> rfl) xs h

def iris (xs : List Triple) (h : Term) :
    Option (Σ ys : List WfIri, {ts : List Triple // Sequence h (ys.map Term.iri) (.ofList ts)}) :=
  typed (fun t => match t with | .iri i => some i | _ => none) Term.iri
    (by intro t y; cases t <;> simp [eq_comm]) xs h

def literals (xs : List Triple) (h : Term) :
    Option (Σ ys : List WfLiteral, {ts : List Triple // Sequence h (ys.map Term.literal) (.ofList ts)}) :=
  typed (fun t => match t with | .literal l => some l | _ => none) Term.literal
    (by intro t y; cases t <;> simp [eq_comm]) xs h

/-- Keep each occurrence and its position, failing on undefined slots. -/
def assign {α : Type} (f : Subject → Option α) :
    (ys : List Subject) → Option {vs : List α // ys.map f = vs.map some}
  | [] => some ⟨[],rfl⟩
  | y :: ys =>
    match e : f y, assign f ys with
    | some v, some vs => some ⟨v :: vs.val, by simp [e, vs.property]⟩
    | _, _ => none

variable {xs : List Triple} {h : Term}

/-- A single successful read consumes the least graph for the
chosen binding, and both slots at each matched cell are functional
in the input. Conversely every such closed binding can be read. -/
theorem sequence_exact (ys : List Term) (side : GraphDen) :
    (∃ r, sequence xs h = some r ∧ r.1 = ys ∧ GraphDen.ofList r.2.val = side) ↔
      ∃ cells, ExactList (.ofList xs) h ⟨cells, ys⟩ ∧ ListFootprint h ⟨cells, ys⟩ side := by
  unfold sequence
  split
  · rename_i e
    constructor
    · rintro ⟨_, bad, _⟩
      contradiction
    · rintro ⟨cells, p, _⟩
      have := ListCheck.read_iff.mpr p
      rw [e] at this
      contradiction
  · rename_i c e
    have p := ListCheck.read_iff.mp e
    constructor
    · rintro ⟨_, he, rfl, rfl⟩
      cases he
      exact ⟨c.cells, p, footprint p.1⟩
    · rintro ⟨cells,q,k⟩
      have eq := p.unique q.1
      subst c
      exact ⟨_,rfl,rfl,(footprint p.1).unique k⟩

theorem sequence_subset {r} (ok : sequence xs h = some r) :
    GraphDen.ofList r.2.val ⊆ GraphDen.ofList xs := by
  obtain ⟨_, p, q⟩ := (sequence_exact ..).mp ⟨_,ok,rfl,rfl⟩
  exact q.least p.1

/-- The reader returns the same members and the very same
enumeration of list edges for all presentations of its input set. -/
theorem sequence_congr {xs' : List Triple} (eq : GraphDen.ofList xs = .ofList xs') (h : Term) :
    sequence xs h = sequence xs' h := by
  have same := ListCheck.read_congr (GraphDen.ofList_eq_iff.mp eq) h
  unfold sequence
  split <;> split
  · rfl
  · grind
  · grind
  · rename_i c hc c' hc'
    have : c = c' := Option.some.inj (hc.symm.trans (same.trans hc'))
    subst c'
    rfl

private theorem decode_complete {α : Type} {f : Term → Option α} {embed : α → Term}
    {inv : ∀ t y, f t = some y → embed y = t} (sec : ∀ y, f (embed y) = some y)
    (ys : List α) : decode f embed inv (ys.map embed) = some ⟨ys,rfl⟩ := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change decode f embed inv (embed y :: ys.map embed) = _
    rw [decode]
    split
    · rename_i y' ys' hy hys
      cases Option.some.inj ((sec y).symm.trans hy)
      cases Option.some.inj (ih.symm.trans hys)
      rfl
    · rename_i _ no
      exact (no _ _ (sec y) ih).elim

private theorem typed_exact {α : Type} {f : Term → Option α} {embed : α → Term}
    {inv : ∀ t y, f t = some y → embed y = t} (sec : ∀ y, f (embed y) = some y)
    (ys : List α) (side : GraphDen) :
    (∃ r, typed f embed inv xs h = some r ∧ r.1 = ys ∧ GraphDen.ofList r.2.val = side) ↔
      ∃ cells, ExactList (.ofList xs) h ⟨cells, ys.map embed⟩ ∧
        ListFootprint h ⟨cells, ys.map embed⟩ side := by
  rw [← sequence_exact]
  constructor
  · rintro ⟨r,ok,rfl,rfl⟩
    obtain ⟨⟨_,_⟩, he, tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,_,e⟩ := Option.bind_eq_some_iff.mp tail
    cases e
    exact ⟨_,he,v.property.symm,rfl⟩
  · rintro ⟨⟨ts,edges⟩,ok,e,rfl⟩
    change ts = _ at e
    subst ts
    refine ⟨⟨ys,edges⟩,?_,rfl,rfl⟩
    apply Option.bind_eq_some_iff.mpr
    exact ⟨_, ok, Option.bind_eq_some_iff.mpr ⟨_, decode_complete sec ys, rfl⟩⟩

theorem subjects_exact (ys : List Subject) (side : GraphDen) :
    (∃ r, subjects xs h = some r ∧ r.1 = ys ∧ GraphDen.ofList r.2.val = side) ↔
      ∃ cells, ExactList (.ofList xs) h ⟨cells, ys.map Subject.toTerm⟩ ∧
        ListFootprint h ⟨cells, ys.map Subject.toTerm⟩ side :=
  typed_exact (by intro y; cases y <;> rfl) ys side

theorem iris_exact (ys : List WfIri) (side : GraphDen) :
    (∃ r, iris xs h = some r ∧ r.1 = ys ∧ GraphDen.ofList r.2.val = side) ↔
      ∃ cells, ExactList (.ofList xs) h ⟨cells, ys.map Term.iri⟩ ∧
        ListFootprint h ⟨cells, ys.map Term.iri⟩ side :=
  typed_exact (by intro y; rfl) ys side

theorem literals_exact (ys : List WfLiteral) (side : GraphDen) :
    (∃ r, literals xs h = some r ∧ r.1 = ys ∧ GraphDen.ofList r.2.val = side) ↔
      ∃ cells, ExactList (.ofList xs) h ⟨cells, ys.map Term.literal⟩ ∧
        ListFootprint h ⟨cells, ys.map Term.literal⟩ side :=
  typed_exact (by intro y; rfl) ys side

private theorem typed_subset {α : Type} {f : Term → Option α} {embed : α → Term}
    {inv : ∀ t y, f t = some y → embed y = t} {r} (ok : typed f embed inv xs h = some r) :
    GraphDen.ofList r.2.val ⊆ GraphDen.ofList xs := by
  obtain ⟨⟨_,_⟩, he, tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp tail
  cases e
  exact sequence_subset he

theorem subjects_subset {r} (ok : subjects xs h = some r) :
    GraphDen.ofList r.2.val ⊆ GraphDen.ofList xs := typed_subset ok

theorem iris_subset {r} (ok : iris xs h = some r) :
    GraphDen.ofList r.2.val ⊆ GraphDen.ofList xs := typed_subset ok

theorem literals_subset {r} (ok : literals xs h = some r) :
    GraphDen.ofList r.2.val ⊆ GraphDen.ofList xs := typed_subset ok

theorem assign_iff {α : Type} (f : Subject → Option α) (ys : List Subject) (vs : List α) :
    (∃ r, assign f ys = some r ∧ r.val = vs) ↔ ys.map f = vs.map some := by
  constructor
  · rintro ⟨r,_,rfl⟩
    exact r.property
  · induction ys generalizing vs with
    | nil => cases vs <;> simp [assign]
    | cons y ys ih =>
      cases vs with
      | nil => simp
      | cons v vs =>
        simp only [List.map_cons,List.cons.injEq]
        rintro ⟨e,rest⟩
        obtain ⟨r,ok,rfl⟩ := ih vs rest
        rw [assign]
        split
        · rename_i v' r' hv hr
          cases Option.some.inj (e.symm.trans hv)
          cases Option.some.inj (ok.symm.trans hr)
          exact ⟨_,rfl,rfl⟩
        · grind

#print axioms footprint
#print axioms sequence
#print axioms subjects
#print axioms iris
#print axioms literals
#print axioms assign
#print axioms assign_iff
#print axioms sequence_exact
#print axioms sequence_subset
#print axioms sequence_congr
#print axioms subjects_exact
#print axioms iris_exact
#print axioms literals_exact
#print axioms subjects_subset
#print axioms iris_subset
#print axioms literals_subset

end L4Factoidal.OWL.Mapping.Match
