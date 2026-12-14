/-
OWL 2 Mapping §3.1.1. Finite examples over graph denotations and
explicit retrieval results. No external document access is involved.
-/
import L4Factoidal.OWL.MappingIncludes

namespace L4Factoidal.OWL.Mapping.IncludeTests
open L4Factoidal.RDF Include

private def root : Subject := .iri ⟨"urn:example:root", rfl⟩
private def first : WfIri := ⟨"urn:example:first", rfl⟩
private def second : WfIri := ⟨"urn:example:second", rfl⟩
private def header : Triple := ⟨root, rdfType, .iri owlOntology⟩
private def edge (i : WfIri) : Triple := ⟨root, owlImports, .iri i⟩
private def start (i : WfIri) : GraphDen := .ofList [header, edge i]
private def link (i : WfIri) : GraphDen := {edge i}

private theorem type_ne : rdfType ≠ owlImports := by decide
private theorem first_ne : first ≠ second := by decide

private theorem request_iff {x : Subject} {i j : WfIri} :
    Request (start i) x j ↔ x = root ∧ j = i := by
  simp [Request, start, header, edge, type_ne, Ne.symm type_ne]

example (fetch : WfIri → Option GraphDen) (result : GraphDen) :
    Includes fetch {header} result ↔ result = {header} :=
  Includes.no_imports (by simp [header, Ne.symm type_ne])

-- The predicate alone, without an ontology type triple for the same
-- subject, cannot trigger retrieval.
example (fetch : WfIri → Option GraphDen) (result : GraphDen) :
    Includes fetch (link first) result ↔ result = link first :=
  Includes.no_pairs (by simp [Request, link, edge, type_ne])

private theorem keep {fetch : WfIri → Option GraphDen}
    (act : Action fetch (start first) root first (start first)) :
    Includes fetch (start first) (start first) := by
  apply Run.step (request_iff.mpr ⟨rfl, rfl⟩) (fun h => h) act
  refine .done ?_
  intro x i pair
  obtain ⟨rfl, rfl⟩ := request_iff.mp pair
  exact .inr ⟨rfl, rfl⟩

theorem unresolved : Includes (fun _ => none) (start first) (start first) :=
  keep (.unresolved rfl)

theorem imported :
    Includes (fun _ => some {header}) (start first) (start first) :=
  keep (.imported rfl ⟨root, rfl⟩)

-- Even an unresolved document is considered once per subject and IRI.
example : ¬ mark (fun _ _ => False) root first (.bnode "another") first :=
  by simp [mark, root]

private theorem ground (i : WfIri) (b : BNodeId) : ¬ Occurs (start i) b := by
  simp [Occurs, start, header, edge, root, InTerm]

private theorem no_header (i : WfIri) : Headerless (link i) := by
  simp [Headerless, link, edge, type_ne]

private theorem swap {i j : WfIri} (ne : i ≠ j) :
    included (start i) (link j) root i = start j := by
  apply GraphDen.ext
  intro t
  have a : header ≠ edge i := fun h => type_ne (congrArg Triple.p h)
  have b : edge j ≠ edge i := by simpa [edge] using Ne.symm ne
  change ((t ∈ start i ∨ t ∈ link j) ∧ t ≠ edge i) ↔ t ∈ start j
  simp only [start, link, GraphDen.mem_ofList, List.mem_cons, List.not_mem_nil,
    or_false, GraphDen.mem_singleton]
  constructor
  · rintro ⟨(h | h) | h, hn⟩
    · exact .inl h
    · exact False.elim (hn h)
    · exact .inr h
  · rintro (rfl | rfl)
    · exact ⟨.inl (.inl rfl), a⟩
    · exact ⟨.inr rfl, b⟩

/-- A headerless document contributes a second request on the original
IRI subject. Its successor reintroduces the first pair. The terminal
condition uses the visited pairs and allows that triple to remain. -/
theorem cycle :
    Includes (fun i => some (if i = first then link second else link first))
      (start first) (start first) := by
  refine .step (x := root) (i := first) (request_iff.mpr ⟨rfl, rfl⟩) (fun h => h)
    (.merged (doc := link second) (by simp) (no_header _)
      (.self fun b h => False.elim (ground _ b h))) ?_
  rw [swap first_ne]
  refine .step (x := root) (i := second) (request_iff.mpr ⟨rfl, rfl⟩)
    (by simp [mark, first_ne])
    (.merged (doc := link first) (by simp [Ne.symm first_ne]) (no_header _)
      (.self fun b h => False.elim (ground _ b h))) ?_
  rw [swap (Ne.symm first_ne)]
  refine .done ?_
  intro x i pair
  obtain ⟨rfl, rfl⟩ := request_iff.mp pair
  exact .inl (.inr ⟨rfl, rfl⟩)

-- The incoming graph and requesting ontology have a spelling in common.
-- Both occurrences in the incoming self-loop must move together.
private def owner : Subject := .bnode "x"
private def base : GraphDen := .ofList
  [⟨owner, rdfType, .iri owlOntology⟩, ⟨owner, owlImports, .iri first⟩]
private def loop (b : BNodeId) : GraphDen :=
  {⟨.bnode b, rdfsLabel, .bnode b⟩}

private theorem loop_occurs {x y : BNodeId} : Occurs (loop x) y ↔ y = x := by
  simp [Occurs, loop, InTerm, eq_comm]

theorem collision : ¬ FreshCopy base (loop "x") (loop "x") := by
  intro same
  exact same.apart "x" ⟨⟨owner, rdfType, .iri owlOntology⟩,
    List.mem_cons_self .., .inl rfl⟩ (loop_occurs.mpr rfl)

private theorem renamed : FreshCopy base (loop "x") (loop "fresh") := by
  constructor
  · intro b old new
    obtain rfl := loop_occurs.mp new
    simp [Occurs, base, owner, InTerm] at old
  · refine ⟨fun _ => "fresh", fun b c hb hc _ =>
      (loop_occurs.mp hb).trans (loop_occurs.mp hc).symm, ?_, ?_⟩
    · intro t ht
      rw [loop, GraphDen.mem_singleton] at ht
      subst t
      exact ⟨⟨.bnode "fresh", rdfsLabel, .bnode "fresh"⟩, rfl, rfl, rfl, rfl⟩
    · intro t ht
      rw [loop, GraphDen.mem_singleton] at ht
      subst t
      exact ⟨⟨.bnode "x", rdfsLabel, .bnode "x"⟩, rfl, rfl, rfl, rfl⟩

theorem apart_merge : Includes (fun _ => some (loop "x")) base
    (included base (loop "fresh") owner first) := by
  refine .step (x := owner) (i := first) ?_ (fun h => h)
    (.merged rfl ?_ renamed) (.done ?_)
  · simp [Request, base]
  · simp [Headerless, loop]
  · intro x i pair
    have edge' := pair.2
    simp [base, loop, Ne.symm type_ne] at edge'
    exact False.elim (edge'.2 edge'.1.1 edge'.1.2)

example (g : GraphDen) : edge first ∉ included g (link first) root first :=
  by simp [edge]

#print axioms unresolved
#print axioms imported
#print axioms cycle
#print axioms collision
#print axioms apart_merge
end L4Factoidal.OWL.Mapping.IncludeTests
