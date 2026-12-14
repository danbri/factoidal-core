/-
Finite implementation of OWL 2 Mapping to RDF Graphs Tables 4–10 for
clients targeting OWL 2 DL. Input triples have already been expanded
by §3.1.1 includes. Resolution of the import closure is external.
-/
import L4Factoidal.OWL.MappingPreparation
import L4Factoidal.OWL.MappingHeaderCheck
import L4Factoidal.OWL.MappingDeclarationCheck
import L4Factoidal.OWL.MappingAnnotationCheck

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct

structure Preparation where
  header : HeaderResult
  /-- After Tables 5–6, before Table 10. Use this for Decl and RIND. -/
  original : List Triple
  /-- After Table 10. Ontology annotations are on header.node. -/
  result : ANN.Rows

/-- An empty list of imported declarations means no imported
declarations are in scope. The caller supplies this information,
including for imports that contribute no local triples. -/
def prepare (xs : List Triple) (imported : List (EntityKind × WfIri) := []) : Option Preparation :=
  (checkedHeader xs).bind fun h =>
    let original := declarationResidualList h.rest
    if compatible original imported then
      some ⟨h, original, ANN.read (allDecl original imported .annotationProperty) original⟩
    else none

variable {xs : List Triple} {imported : List (EntityKind × WfIri)} {r : Preparation}

private theorem parts (he : prepare xs imported = some r) :
    checkedHeader xs = some r.header ∧
    r.original = declarationResidualList r.header.rest ∧
    compatible r.original imported = true ∧
    r.result = ANN.read (allDecl r.original imported .annotationProperty) r.original := by
  obtain ⟨h, ok, e⟩ := Option.bind_eq_some_iff.mp he
  dsimp only at e
  split at e
  · rename_i comp
    cases e
    exact ⟨ok, rfl, comp, rfl⟩
  · contradiction

theorem prepare_header (he : prepare xs imported = some r) : checkedHeader xs = some r.header :=
  (parts he).1

theorem prepare_sound (he : prepare xs imported = some r) :
    GraphDen.ofList r.original = declarationResidual (r.header.header.residual (.ofList xs)) ∧
    Prepared (.ofList xs) (ofDeclarations imported) r.header.header r.result.den := by
  obtain ⟨ok, orig, comp, read⟩ := parts he
  have original : GraphDen.ofList r.original =
      declarationResidual (r.header.header.residual (.ofList xs)) := by
    rw [orig, declarationResidualList_eq, residual_eq (checkedHeader_some.mp ok).1]
  have header := (checkedHeader_iff xs r.header.header).mp ⟨r.header, ok, rfl⟩
  refine ⟨original, header.1, ?_, ?_⟩
  · rw [← original]
    exact (compatible_iff ..).mp comp
  · have ap : AllDecl (.ofList r.original) (ofDeclarations imported) .annotationProperty =
        fun i => allDecl r.original imported .annotationProperty i = true :=
      funext fun i => propext (allDecl_iff ..).symm
    rw [← original, ap, read]
    exact ANN.read_run ..

/-- Success characterizes the header and initialization checks.
The returned run is sound. Later stages still have to consume the
remaining triples and check all structural restrictions. -/
theorem prepare_iff (xs : List Triple) (imported : List (EntityKind × WfIri)) :
    (∃ r, prepare xs imported = some r) ↔
      ∃ h, Header.Clean (.ofList xs) h ∧
        Compatible (AllDecl (declarationResidual (h.residual (.ofList xs))) (ofDeclarations imported)) := by
  constructor
  · rintro ⟨r, he⟩
    exact ⟨r.header.header, (checkedHeader_iff ..).mp ⟨_, prepare_header he, rfl⟩,
      (prepare_sound he).2.compatible⟩
  · rintro ⟨h, clean, comp⟩
    obtain ⟨r, ok, rfl⟩ := (checkedHeader_iff ..).mpr clean
    have c : compatible (declarationResidualList r.rest) imported = true := by
      rw [compatible_iff, declarationResidualList_eq, residual_eq (checkedHeader_some.mp ok).1]
      exact comp
    simp [prepare, ok, c]

theorem prepare_success_congr {ys : List Triple} {more : List (EntityKind × WfIri)}
    (g : GraphDen.ofList xs = GraphDen.ofList ys) (d : ofDeclarations imported = ofDeclarations more) :
    (∃ r, prepare xs imported = some r) ↔ ∃ r, prepare ys more = some r := by
  rw [prepare_iff, prepare_iff, g, d]

#print axioms prepare_header
#print axioms prepare_sound
#print axioms prepare_iff
#print axioms prepare_success_congr

end L4Factoidal.OWL.Mapping
