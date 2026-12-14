/-
OWL 2 Mapping to RDF Graphs, §3.2.5. Proof controls for global
annotation priority, consumption of Table 17 links, and the Table 18
requirement that the final graph be empty. Inputs here are the state
after expression parsing, with the Table 10 annotation already recorded.
-/
import L4Factoidal.OWL.MappingSpec

namespace L4Factoidal.OWL.Mapping.Axioms.RunTests
open L4Factoidal.RDF Struct Struct.Structural

private def i : WfIri := ⟨"urn:Child", rfl⟩
private def j : WfIri := ⟨"urn:Person", rfl⟩
private def k : WfIri := ⟨"urn:Kim", rfl⟩
private def maps : Assignments where
  CE x := if x = .iri i then some (.cls i) else if x = .iri j then some (.cls j) else none
  DR _ := none
  OPE _ := none
  DPE _ := none
  AP _ := none

private def note : Annotation := .mk [] rdfsComment (.lit (Literal.string "example"))
private def ann : ANN.Store := fun x =>
  if x = .bnode "a" then images annotationId [note] else fun _ => False

private def sub : Triple := ⟨.iri i, rdfsSubClassOf, .iri j⟩
private def same : Triple := ⟨.iri k, owlSameAs, .bnode "z"⟩
private def graph : GraphDen := {sub} ∪ frame owlAxiom "a" sub ∪ {same}
private def marked : Pattern :=
  ⟨⟨sub, .subClassOf [] (.cls i) (.cls j)⟩, ∅, some (.bnode "a")⟩
private def plain : Pattern :=
  ⟨⟨same, .sameIndividual [] [.named k, .anon "z"]⟩, ∅, none⟩

private theorem marked_triples : marked.triples = {sub} ∪ frame owlAxiom "a" sub := by
  apply GraphDen.ext
  intro t
  simp [Pattern.triples, Pattern.extra, Pattern.direct, marked, carrier, sub]

private theorem plain_triples : plain.triples = {same} := by
  apply GraphDen.ext
  intro t
  simp [Pattern.triples, Pattern.extra, Pattern.direct, plain, carrier, same]

private theorem marked_annotated : marked.annotated ann := Option.some_ne_none _

private theorem marked_next : Next maps ann graph marked := by
  refine ⟨⟨.inl ⟨.subClassOf (x := .iri i) (y := .iri j) rfl rfl, rfl⟩,
    .inl ⟨"a", fun _ h => .inl (.inr h), rfl⟩, ?_⟩, .inl ?_⟩
  · rw [marked_triples]
    exact fun _ h => .inl h
  · exact marked_annotated

private theorem frame_shape {t : Triple} (h : t ∈ frame owlAxiom "a" sub) :
    t.s = .bnode "a" ∧ ∃ x, t.o = .iri x := by
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, _, rfl⟩

private theorem no_frame {g : GraphDen} (subgraph : g ⊆ graph) :
    ¬ ∃ b, Reifies g owlAxiom b same := by
  rintro ⟨b, h⟩
  have target := subgraph ((reifies_iff ..).mp h).2.2.2
  rcases target with (e | hf) | e
  · cases e
  · obtain ⟨_, e⟩ := (frame_shape hf).2
    cases e
  · cases e

private theorem plain_matches {g : GraphDen} (subgraph : g ⊆ graph) (mem : same ∈ g) :
    Matches maps g plain := by
  refine ⟨.inl ⟨.sameIndividual (.iri k) (.bnode "z"), rfl⟩,
    .inr ⟨no_frame subgraph, rfl⟩, ?_⟩
  rw [plain_triples]
  rintro _ rfl
  exact mem

/-- Both main triples are present, and they are independent. Global
priority nevertheless rules out taking the unannotated one first. -/
theorem priority : Matches maps graph plain ∧ ¬ Next maps ann graph plain ∧
    Next maps ann graph marked := by
  refine ⟨plain_matches (fun _ h => h) (.inr rfl), fun bad => ?_, marked_next⟩
  exact bad.priority marked_next.1 marked_annotated rfl

private theorem after_marked : remove graph marked.triples = {same} := by
  rw [marked_triples]
  apply GraphDen.ext
  intro t
  constructor
  · rintro ⟨h, no⟩
    exact Or.resolve_left h no
  · rintro rfl
    refine ⟨.inr rfl, ?_⟩
    rintro (e | hf)
    · cases congrArg Triple.o e
    · cases (frame_shape hf).1

private theorem plain_next : Next maps ann {same} plain := by
  have subgraph : ({same} : GraphDen) ⊆ graph := fun _ h => .inr h
  refine ⟨plain_matches subgraph rfl, .inr ?_⟩
  intro m hm
  have e : m.row.main = same := hm.removes.1
  have direct : m.direct = none := by simp [Pattern.direct, e, carrier, same]
  have src := hm.2.1
  rw [e, direct] at src
  have empty : m.source = none := by
    rcases src with ⟨b, hf, _⟩ | ⟨_, h⟩
    · exact False.elim (no_frame subgraph ⟨b, hf⟩)
    · exact h
  simp [Pattern.annotated, direct, empty]

private def result : Result :=
  insertId (axiomId (.subClassOf [note] (.cls i) (.cls j)))
    (insertId (axiomId (.sameIndividual [] [.named k, .anon "z"])) (fun _ => False))

/-- Exactly two structural axioms, with no bare copy of the subclass
axiom. All four reification triples have also been consumed. -/
theorem complete : Run maps ann graph result ∅ ∧ LegacyRun maps ∅ (fun _ => False) := by
  have e : plain.result ann = axiomId plain.row.body := by
    have eq : get ann none = images annotationId [] := by
      funext x
      simp [get, images, image, members]
    change decorateId (get ann none) (axiomId plain.row.body) = _
    rw [eq, ← axiomId_decorate]
    rfl
  have last : remove {same} plain.triples = ∅ := by
    rw [plain_triples]
    exact GraphDen.ext fun _ => ⟨fun h => h.2 h.1, fun h => h.elim⟩
  refine ⟨?_, .done⟩
  change Run maps ann graph (insertId (marked.result ann)
    (insertId (axiomId plain.row.body) (fun _ => False))) ∅
  rw [← e]
  apply Run.step marked_next
  rw [after_marked]
  apply Run.step plain_next
  rw [last]
  exact .done fun _ h => h.removes.1

/-- A type triple alone does not decide annotation placement. Even
before rejecting inappropriate uses of reserved vocabulary, a class
assertion with that main triple cannot take the carrier's annotations
directly. -/
theorem direct_depends_on_row :
    let main := typeTriple (.bnode "a") owlNegativePropertyAssertion
    let neg : Pattern := ⟨⟨main, .negativeObjectPropertyAssertion [] (.prop i) (.named j)
      (.named k)⟩, negativeSide "a" (.iri j) (.iri i) owlTargetIndividual (.iri k),
      some (.bnode "a")⟩
    let cls : Pattern := ⟨⟨main, .classAssertion [] (.cls owlNegativePropertyAssertion)
      (.anon "a")⟩, ∅, none⟩
    neg.direct = some (.bnode "a") ∧ neg.annotated ann ∧
      cls.direct = none ∧ ¬ cls.annotated ann :=
  ⟨rfl, ⟨annotationId note, note, List.mem_cons_self, rfl⟩, rfl, fun h => h rfl⟩

/-- Table 18 has no rule that can absorb a stranded frame. Every
legacy main triple must have an IRI subject. -/
theorem leftover (xs : Result) : ¬ LegacyRun maps (frame owlAxiom "a" sub) xs := by
  intro run
  obtain ⟨row, side, h, _, used, _⟩ := run.accounted (t := typeTriple (.bnode "a") owlAxiom)
    (.inl rfl)
  have main : row.main ∈ frame owlAxiom "a" sub := used (.inl rfl)
  have blank := (frame_shape main).1
  cases h <;> cases blank

#print axioms priority
#print axioms complete
#print axioms direct_depends_on_row
#print axioms leftover

end L4Factoidal.OWL.Mapping.Axioms.RunTests
