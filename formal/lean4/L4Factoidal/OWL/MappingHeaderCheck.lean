/-
Finite implementation of OWL 2 Mapping to RDF Graphs §3.1.2, Table 4.
Input triples present a single RDF graph after the include step.
Duplicates in the presentation do not generate additional matches.
-/
import L4Factoidal.OWL.MappingHeader

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF

structure HeaderResult where
  node : Subject
  version : Option WfIri
  imports : List WfIri
  rest : List Triple
  deriving Repr

def HeaderResult.header (r : HeaderResult) : Header :=
  ⟨r.node, r.version, fun i => i ∈ r.imports⟩

private def uniqueItem {α : Type} [DecidableEq α] : List α → Option α
  | [] => none
  | x :: xs => if xs.all (fun y => y == x) then some x else none

private theorem uniqueItem_iff {α : Type} [DecidableEq α] (xs : List α) (a : α) :
    uniqueItem xs = some a ↔ a ∈ xs ∧ ∀ b ∈ xs, b = a := by
  cases xs with
  | nil => simp [uniqueItem]
  | cons x xs =>
    simp only [uniqueItem, List.all_eq_true, beq_iff_eq, List.mem_cons, forall_eq_or_imp]
    split <;> simp_all <;> grind

private def optional {α : Type} [DecidableEq α] (xs : List α) : Option (Option α) :=
  if xs.isEmpty then some none else (uniqueItem xs).map some

private theorem optional_iff {α : Type} [DecidableEq α] (xs : List α) (o : Option α) :
    optional xs = some o ↔ ∀ a, o = some a ↔ a ∈ xs := by
  unfold optional
  split
  · rename_i empty
    have := List.isEmpty_iff.mp empty
    subst xs
    cases o <;> simp
  · rename_i nonempty
    cases o with
    | none =>
      cases xs <;> simp_all
      rename_i x xs
      exact ⟨x, fun ne => (ne rfl).elim⟩
    | some b =>
      rw [Option.map_eq_some_iff]
      simp only [Option.some.injEq, exists_eq_right, uniqueItem_iff]
      constructor
      · rintro ⟨mem, all⟩ a
        exact ⟨fun eq => eq ▸ mem, fun h => (all _ h).symm⟩
      · exact fun h => ⟨(h b).mp rfl, fun a ha => ((h a).mpr ha).symm⟩

private theorem negated (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

private def candidates (xs : List Triple) : List Subject :=
  (xs.filter (fun t => decide (t.p = rdfType ∧ t.o = .iri owlOntology) &&
    !xs.any (fun e => decide (e.o = t.s.toTerm ∧
      (⟨e.s, rdfType, .iri owlOntology⟩ : Triple) ∈ xs ∧
      (⟨.iri e.p, rdfType, .iri owlOntologyProperty⟩ : Triple) ∈ xs)))).map Triple.s

private theorem candidates_iff (xs : List Triple) (x : Subject) :
    x ∈ candidates xs ↔ Header.Candidate (.ofList xs) x := by
  simp only [candidates, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, negated, List.any_eq_true,
    Header.Candidate, GraphDen.mem_ofList]
  constructor
  · rintro ⟨⟨s,p,o⟩, ⟨mem, ⟨rfl,rfl⟩, no⟩, rfl⟩
    exact ⟨mem, no⟩
  · exact fun h => ⟨⟨x,rdfType,.iri owlOntology⟩, ⟨h.1, ⟨rfl,rfl⟩, h.2⟩, rfl⟩

private def iriObjects (xs : List Triple) (x : Subject) (p : WfIri) : List WfIri :=
  xs.filterMap fun t => match t.o with
    | .iri i => if t.s = x ∧ t.p = p then some i else none
    | _ => none

private theorem iriObjects_iff (xs : List Triple) (x : Subject) (p i : WfIri) :
    i ∈ iriObjects xs x p ↔ (⟨x,p,.iri i⟩ : Triple) ∈ xs := by
  rw [iriObjects, List.mem_filterMap]
  constructor
  · rintro ⟨⟨s,q,o⟩, mem, h⟩
    cases o <;> simp at h
    grind
  · exact fun h => ⟨⟨x,p,.iri i⟩, h, by simp⟩

private def versions (xs : List Triple) (x : Subject) : List WfIri :=
  match x with
  | .iri _ => iriObjects xs x owlVersionIRI
  | .bnode _ => []

private theorem versions_iff (xs : List Triple) (x : Subject) (i : WfIri) :
    i ∈ versions xs x ↔ Header.Version (.ofList xs) x i := by
  cases x <;> simp [versions, iriObjects_iff, Header.Version]

private def consumed (x : Subject) (v : Option WfIri) (is : List WfIri) (t : Triple) :
    Decidable (Header.consumes ⟨x, v, fun i => i ∈ is⟩ t) := by
  cases t with
  | mk s p o =>
    cases o <;> simp only [Header.consumes] <;> infer_instance

private def build (xs : List Triple) (x : Subject) (v : Option WfIri) : HeaderResult :=
  let is := iriObjects xs x owlImports
  ⟨x, v, is, xs.filter (fun t => !@decide _ (consumed x v is t))⟩

/-- Return the unique match and the exact remainder of Table 4.
Even a successful match may leave malformed triples in the remainder. -/
def extractHeader (xs : List Triple) : Option HeaderResult :=
  (uniqueItem (candidates xs)).bind fun x =>
    (optional (versions xs x)).map (build xs x)

private theorem result_iff (xs : List Triple) (r : HeaderResult) :
    extractHeader xs = some r ↔ ∃ x v,
      (Header.Candidate (.ofList xs) x ∧ ∀ y, Header.Candidate (.ofList xs) y → y = x) ∧
      (∀ i, v = some i ↔ Header.Version (.ofList xs) x i) ∧ build xs x v = r := by
  simp only [extractHeader, Option.bind_eq_some_iff, Option.map_eq_some_iff, uniqueItem_iff,
    candidates_iff, optional_iff, versions_iff, exists_and_left]

theorem extractHeader_iff (xs : List Triple) (h : Header) :
    (∃ r, extractHeader xs = some r ∧ r.header = h) ↔ Header.Unique (.ofList xs) h := by
  rw [Header.unique_iff]
  constructor
  · rintro ⟨r, ok, rfl⟩
    obtain ⟨x, v, cand, ver, rfl⟩ := (result_iff _ _).mp ok
    exact ⟨cand, ver, fun i => iriObjects_iff xs x owlImports i⟩
  · rintro ⟨cand, ver, imp⟩
    refine ⟨build xs h.node h.version, (result_iff _ _).mpr ⟨_, _, cand, ver, rfl⟩, ?_⟩
    exact Header.ext rfl rfl fun i => (iriObjects_iff _ _ _ i).trans (imp i).symm

theorem residual_eq {xs : List Triple} {r : HeaderResult} (he : extractHeader xs = some r) :
    GraphDen.ofList r.rest = r.header.residual (.ofList xs) := by
  obtain ⟨x, v, _, _, rfl⟩ := (result_iff _ _).mp he
  apply GraphDen.ext
  intro t
  simp only [Header.mem_residual, GraphDen.mem_ofList, build, List.mem_filter, negated,
    decide_eq_true_eq, HeaderResult.header]

/-- For the OWL 2 DL fragment, additionally require that no unmatched
triples use the reserved import and version predicates. This check
does not validate the other residual triples or the actual IRIs. -/
def checkedHeader (xs : List Triple) : Option HeaderResult :=
  (extractHeader xs).filter fun r =>
    r.rest.all (fun t => decide (t.p ≠ owlImports ∧ t.p ≠ owlVersionIRI))

theorem checkedHeader_some {xs : List Triple} {r : HeaderResult} :
    checkedHeader xs = some r ↔ extractHeader xs = some r ∧
      ∀ t ∈ r.rest, t.p ≠ owlImports ∧ t.p ≠ owlVersionIRI := by
  simp only [checkedHeader, Option.filter_eq_some_iff, List.all_eq_true, decide_eq_true_eq]

theorem checkedHeader_iff (xs : List Triple) (h : Header) :
    (∃ r, checkedHeader xs = some r ∧ r.header = h) ↔ Header.Clean (.ofList xs) h := by
  rw [Header.Clean, ← extractHeader_iff]
  constructor
  · rintro ⟨r, he, rfl⟩
    obtain ⟨ok, clean⟩ := checkedHeader_some.mp he
    rw [← residual_eq ok]
    exact ⟨⟨r, ok, rfl⟩, clean⟩
  · rintro ⟨⟨r, ok, rfl⟩, clean⟩
    rw [← residual_eq ok] at clean
    exact ⟨r, checkedHeader_some.mpr ⟨ok, clean⟩, rfl⟩

/-- Compare the resulting import and residual presentations as sets. -/
def HeaderResult.denote (r : HeaderResult) : Header × GraphDen :=
  (r.header, .ofList r.rest)

private theorem invariant {parse : List Triple → Option HeaderResult}
    {spec : GraphDen → Header → Prop}
    (iff_spec : ∀ xs h, (∃ r, parse xs = some r ∧ r.header = h) ↔ spec (.ofList xs) h)
    (residual : ∀ {xs r}, parse xs = some r →
      GraphDen.ofList r.rest = r.header.residual (.ofList xs))
    {xs ys : List Triple} (same : GraphDen.ofList xs = GraphDen.ofList ys) :
    (parse xs).map HeaderResult.denote = (parse ys).map HeaderResult.denote := by
  have result (ts : List Triple) (h : Header) (g : GraphDen) :
      (parse ts).map HeaderResult.denote = some (h, g) ↔
      spec (.ofList ts) h ∧ h.residual (.ofList ts) = g := by
    rw [Option.map_eq_some_iff, ← iff_spec]
    constructor
    · rintro ⟨r, ok, same⟩
      cases same
      exact ⟨⟨r, ok, rfl⟩, (residual ok).symm⟩
    · rintro ⟨⟨r, ok, rfl⟩, rfl⟩
      exact ⟨r, ok, Prod.ext rfl (residual ok)⟩
  apply Option.ext
  rintro ⟨h, g⟩
  rw [result, result, same]

theorem extractHeader_congr {xs ys : List Triple}
    (same : GraphDen.ofList xs = GraphDen.ofList ys) :
    (extractHeader xs).map HeaderResult.denote = (extractHeader ys).map HeaderResult.denote :=
  invariant extractHeader_iff residual_eq same

theorem checkedHeader_congr {xs ys : List Triple}
    (same : GraphDen.ofList xs = GraphDen.ofList ys) :
    (checkedHeader xs).map HeaderResult.denote = (checkedHeader ys).map HeaderResult.denote :=
  invariant checkedHeader_iff (fun h => residual_eq (checkedHeader_some.mp h).1) same

#print axioms extractHeader_iff
#print axioms residual_eq
#print axioms checkedHeader_iff
#print axioms extractHeader_congr
#print axioms checkedHeader_congr

end L4Factoidal.OWL.Mapping
