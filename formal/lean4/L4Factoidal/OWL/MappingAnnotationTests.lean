/-
OWL 2 Mapping §§3.2.2–3.2.3 and 3.2.5. Controls for Table 10 and
the two uses of ANN. Inputs begin after header extraction and use
a fixed AP assignment. Later parsing stages see any residual triples.
-/
import L4Factoidal.OWL.MappingAnnotationCheck

namespace L4Factoidal.OWL.Mapping.ANN.Tests
open L4Factoidal.RDF Struct Struct.Structural

private def i : WfIri := ⟨"urn:test:ontology", rfl⟩
private def j : WfIri := ⟨"urn:test:value", rfl⟩
private def other : WfIri := ⟨"urn:test:other", rfl⟩
private def ap (p : WfIri) : Bool := p == rdfsLabel || p == rdfsComment
private def tagged : WfLiteral := ⟨⟨"chat", rdfLangString, some "fr", none⟩, rfl⟩
private def directed : WfLiteral := ⟨⟨"chat", rdfDirLangString, some "fr", some .ltr⟩, rfl⟩

private def main : Triple := ⟨.iri i, rdfsLabel, .iri j⟩
private def child : Triple := ⟨.bnode "a", rdfsComment, .bnode "value"⟩
private def leaf : Triple := ⟨.bnode "b", rdfsLabel, .literal tagged⟩
private def outer := frameList owlAnnotation "a" main
private def inner := frameList owlAnnotation "b" child
private def nested := [main, child, leaf] ++ outer ++ inner

-- Starting at the outer triple forces the implementation to defer
-- both reifications until it has collected their respective children.
private def complete (xs : List Triple) : Bool :=
  let r := read ap xs
  r.rest.isEmpty && r.entries.length == 3 &&
    match r.onNode (.iri i) with
    | [.mk [.mk [.mk [] p (.lit l)] q (.anon b)] u (.iri v)] =>
      p == rdfsLabel && l == tagged && q == rdfsComment && b == "value" &&
        u == rdfsLabel && v == j
    | _ => false

#guard complete nested
#guard complete nested.reverse
#guard complete (nested ++ nested.reverse)
#guard complete (outer ++ inner ++ [child, main, leaf, child] ++ outer)

-- More levels than in the example above. Verify the full chain
-- down to the terminal literal, with the deepest triple read last.
private def chain (s : Subject) (depth : Nat) (rev : List Triple := []) : List Triple :=
  match depth with
  | 0 => (⟨s, rdfsComment, .literal tagged⟩ :: rev).reverse
  | n+1 =>
    let t : Triple := ⟨s, rdfsLabel, .iri j⟩
    let name := toString n
    chain (.bnode name) n ((frameList owlAnnotation name t).reverse ++ t :: rev)

#guard chain (.iri i) 1 ==
  main :: (frameList owlAnnotation "0" main ++ [⟨.bnode "0", rdfsComment, .literal tagged⟩])

private def follows : Nat → Annotation → Bool
  | 0, .mk [] p (.lit l) => p == rdfsComment && l == tagged
  | n+1, .mk [a] p (.iri k) => p == rdfsLabel && k == j && follows n a
  | _, _ => false

#guard
  let r := read ap (chain (.iri i) 8)
  r.rest.isEmpty && r.entries.length == 9 &&
    match r.onNode (.iri i) with
    | [a] => follows 8 a
    | _ => false

-- A run on another enumeration still witnesses the same input graph.
theorem reordered_run (xs : List Triple) :
    Run (fun p => ap p = true) (start (.ofList xs)) (read ap (xs.reverse ++ xs)).den := by
  have e : GraphDen.ofList (xs.reverse ++ xs) = .ofList xs := by
    apply GraphDen.ext
    intro t
    simp
  exact e ▸ read_run ap (xs.reverse ++ xs)

-- Children are a set at the structural boundary, including siblings
-- with the same property. Construction order and repetition disappear.
theorem siblings (x y : Annotation) :
    annotationId (.mk [x, y, x] rdfsLabel (.iri j)) =
    annotationId (.mk [y, x] rdfsLabel (.iri j)) := by
  apply (annotationId_eq_iff ..).mpr
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  funext a
  simp [images, image, members, or_comm]

-- Table 10 takes only properties marked AP and only OWL 2 values.
private def unknown : Triple := {main with p := other}
private def rdf12 := [{main with o := .literal directed},
  {main with o := .tripleTerm (.iri i) rdfsLabel (.iri j)}]
#guard (read ap (unknown :: main :: rdf12)).rest == unknown :: rdf12
#guard (read (fun p => ap p || p == other) [unknown]).rest.isEmpty
#guard (read ap rdf12).entries.isEmpty
#guard (read ap [main, child, leaf]).entries.length == 3

-- The frame is isolated only after *all* other occurrences of its
-- node disappear. Check subject and object positions independently.
private def blocked (xs : List Triple) : Bool :=
  let r := read ap xs
  r.entries.isEmpty && r.rest == xs && (choose ap r.rest).isNone

#guard blocked (⟨.bnode "a", other, .iri j⟩ :: main :: outer)
#guard blocked (⟨.iri i, other, .bnode "a"⟩ :: main :: outer)
#guard blocked (⟨.bnode "a", owlAnnotatedTarget, .iri i⟩ :: main :: outer)
#guard blocked outer

-- Two reifiers can block each other. Neither main triple qualifies
-- for the bare production, since both frames are complete.
private def back : Triple := ⟨.bnode "b", rdfsComment, .iri i⟩
private def cycle := [back, child] ++ frameList owlAnnotation "a" back ++ inner
#guard blocked cycle
#guard blocked cycle.reverse

theorem cycle_exhausted :
    Exhausted (fun p => ap p = true) (.ofList cycle) ∧ back ∈ GraphDen.ofList cycle :=
  ⟨(none_iff ap cycle).mp rfl, List.mem_cons_self⟩

-- Two frames on one main triple leave an unmatched frame. Check
-- the residual independently of which reifier was consumed.
private def multiple := main :: (outer ++ frameList owlAnnotation "c" main)
private def unmatched (xs : List Triple) : Bool :=
  let r := read ap xs
  r.entries.length == 1 && r.rest.length == 4 &&
    (reifiers r.rest owlAnnotation main).length == 1 && (choose ap r.rest).isNone

#guard unmatched multiple
#guard unmatched multiple.reverse
#guard (read ap (main :: outer.tail)).rest == outer.tail

-- An owl:Axiom frame and the main subclass triple must survive
-- this phase. The annotation on that node is collected separately.
private def sub : Triple := ⟨.iri i, rdfsSubClassOf, .iri j⟩
private def ax := sub :: frameList owlAxiom "a" sub
#guard (read ap (child :: ax)).rest == ax
#guard ((read ap (child :: ax)).onNode (.bnode "a")).length == 1
#guard (read ap (main :: frameList owlAxiom "a" main)).rest == frameList owlAxiom "a" main
#guard (read ap (main :: outer)).rest.isEmpty

-- The type triple has been consumed but RIND must still exclude
-- assertions on the reifier. The original header is treated separately.
private def original : List Triple := ⟨.iri i, rdfType, .iri owlOntology⟩ :: nested
private def detail : Annotation := .mk [.mk [] rdfsLabel (.lit tagged)] rdfsComment (.anon "value")
private def result := (read ap nested).den

#guard isRIND original (.bnode "a")
#guard !isRIND (read ap nested).rest (.bnode "a")
#guard !isRIND original (.iri i)

theorem no_reifier_assertion (xs : List Annotation) (p : WfIri) (v : AnnValue) :
    ¬ Assertion (.ofList original) result
      (axiomId (.annotationAssertion xs p (.anon "a") v)) := by
  rintro ⟨x, _, _, _, plain, _, h⟩
  have eq : Individual.anon "a" = individual x := (AxiomId.annotationAssertion.inj h).2.2.1
  cases x with
  | iri _ => contradiction
  | bnode b =>
    have e : "a" = b := Individual.anon.inj eq
    subst b
    exact plain ((isRIND_iff ..).mp (by decide +kernel))

theorem header_note :
    OntologyAnnotations result (.iri i) (annotationId (.mk [detail] rdfsLabel (.iri j))) := by
  exact ⟨.mk [detail] rdfsLabel (.iri j), List.mem_cons_self, rfl⟩

theorem header_also_assertion :
    Assertion (.ofList original) result
      (axiomId (.annotationAssertion [detail] rdfsLabel (.named i) (.iri j))) :=
  header_assertion _ (.iri i) _ _ _ (RIND.not_iri _ _) header_note

#print axioms reordered_run
#print axioms siblings
#print axioms cycle_exhausted
#print axioms no_reifier_assertion
#print axioms header_note
#print axioms header_also_assertion

end L4Factoidal.OWL.Mapping.ANN.Tests
