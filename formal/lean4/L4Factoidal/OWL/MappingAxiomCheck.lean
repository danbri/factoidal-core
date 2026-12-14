/-
Finite client for the OWL 2 Mapping to RDF Graphs, second edition,
§3.2.5, Tables 16 and 17.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Inputs are candidate axiom occurrences already paired with their main
triples. This step enumerates annotation choices. It assumes the main
and side patterns have been matched. It does not settle ambiguity of
frames or check for unused triples.
-/
import L4Factoidal.OWL.MappingAxiomAnnotations
import L4Factoidal.OWL.MappingAnnotationCheck

namespace L4Factoidal.OWL.Mapping.Axioms
open L4Factoidal.RDF Struct Struct.Structural

/-- Table 16 takes annotations on the carrier itself. Otherwise keep
every matching Table 17 node, using one empty choice only in the
absence of a matching node. -/
def sources (xs : List Triple) (t : Triple) : List (Option Subject) :=
  match carrier t with
  | some u => [some u]
  | none =>
    let bs := reifiers xs owlAxiom t
    if bs.isEmpty then [none] else bs.map fun b => some (.bnode b)

theorem mem_sources_iff (xs : List Triple) (t : Triple) (x : Option Subject) :
    x ∈ sources xs t ↔ Source (.ofList xs) t x := by
  simp only [sources, Source, Via, ← mem_reifiers_iff]
  cases carrier t with
  | some u => simp
  | none =>
    cases reifiers xs owlAxiom t <;> simp [eq_comm]

def picked (s : ANN.Rows) : Option Subject → List Annotation
  | some u => s.onNode u
  | none => []

theorem picked_eq (s : ANN.Rows) (x : Option Subject) :
    images annotationId (picked s x) = get s.den.ann x := by
  cases x with
  | some u => rfl
  | none =>
    funext a
    simp [picked, get, images, image, members]

def attach (s : ANN.Rows) (rs : List Occurrence) : List Axiom :=
  rs.flatMap fun r =>
    (sources s.rest r.main).map fun x => decorate (picked s x) r.body

theorem mem_attach (s : ANN.Rows) (rs : List Occurrence) (a : Axiom) :
    a ∈ attach s rs ↔
      ∃ r ∈ rs, ∃ x, Source s.den.graph r.main x ∧ decorate (picked s x) r.body = a := by
  simp only [attach, List.mem_flatMap, List.mem_map, mem_sources_iff, ANN.Rows.den]

theorem attach_iff (s : ANN.Rows) (rs : List Occurrence) (a : AxiomId) :
    images axiomId (attach s rs) a ↔ Output s.den (fun r => r ∈ rs) a := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨r, hr, x, hx, rfl⟩ := (mem_attach ..).mp hb
    exact ⟨r, x, hr, hx, by rw [axiomId_decorate, picked_eq]⟩
  · rintro ⟨r, x, hr, hx, rfl⟩
    exact ⟨decorate (picked s x) r.body, (mem_attach ..).mpr ⟨r, hr, x, hx, rfl⟩,
      by rw [axiomId_decorate, picked_eq]⟩

/-- A change in presentation, including order and repeated rows,
preserves the structural set of candidate outputs. -/
theorem attach_congr {s t : ANN.Rows} {rs us : List Occurrence} (e : s.den = t.den)
    (h : ∀ r, r ∈ rs ↔ r ∈ us) :
    images axiomId (attach s rs) = images axiomId (attach t us) := by
  funext a
  apply propext
  rw [attach_iff, attach_iff, e, show (fun r => r ∈ rs) = (fun r => r ∈ us)
    from funext fun r => propext (h r)]

/-- An occurrence may contribute alternative decorated copies. The
result always covers every logical body and introduces no new one. -/
theorem correspond_attach (s : ANN.Rows) (rs : List Occurrence) :
    Correspond (fun a => ∃ r ∈ rs, a = r.body) (fun a => a ∈ attach s rs) := by
  apply correspond_iff.mpr
  constructor
  · rintro _ ⟨⟨r, hr, rfl⟩, active⟩
    obtain ⟨x, hx⟩ := source_exists s.den.graph r.main
    exact ⟨decorate (picked s x) r.body,
      ⟨(mem_attach ..).mpr ⟨r, hr, x, hx, rfl⟩, by simpa⟩, by simp⟩
  · rintro a ⟨ha, active⟩
    obtain ⟨r, hr, x, _, rfl⟩ := (mem_attach ..).mp ha
    exact ⟨r.body, ⟨⟨r, hr, rfl⟩, by simpa using active⟩, by simp⟩

#print axioms mem_sources_iff
#print axioms attach_iff
#print axioms attach_congr
#print axioms correspond_attach

end L4Factoidal.OWL.Mapping.Axioms
