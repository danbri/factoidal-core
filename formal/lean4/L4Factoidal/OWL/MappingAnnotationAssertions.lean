/-
OWL 2 Mapping to RDF Graphs, Second Edition, §3.2.5.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Executable projection of the annotation rows to annotation assertions.
Use Table 8 on the original graph. A row can also contribute an ontology
annotation (§3.2.3). That association gives no exemption from §3.2.5.
-/
import L4Factoidal.OWL.MappingAnnotationCheck
import L4Factoidal.OWL.MappingDecoration

namespace L4Factoidal.OWL.Mapping.ANN
open L4Factoidal.RDF Struct Struct.Structural

private def asAssertion : Subject × Annotation → Axiom
  | (x, .mk xs p v) => .annotationAssertion xs p (individual x) v

def Rows.assertions (r : Rows) (original : List Triple) : List Axiom :=
  (r.entries.filter (fun row => !isRIND original row.1)).map asAssertion

theorem Rows.mem_assertions (r : Rows) (original : List Triple) (a : Axiom) :
    a ∈ r.assertions original ↔
      ∃ x xs p v, ¬ RIND (.ofList original) x ∧ (x, .mk xs p v) ∈ r.entries ∧
        a = .annotationAssertion xs p (individual x) v := by
  simp only [assertions, List.mem_map, List.mem_filter, Bool.not_eq_true',
    ← Bool.not_eq_true, isRIND_iff]
  constructor
  · rintro ⟨⟨x, ⟨xs, p, v⟩⟩, ⟨h, hx⟩, rfl⟩
    exact ⟨x, xs, p, v, hx, h, rfl⟩
  · rintro ⟨x, xs, p, v, hx, h, rfl⟩
    exact ⟨(x, .mk xs p v), ⟨h, hx⟩, rfl⟩

private theorem on_row (r : Rows) (x : Subject) (a : AnnotationId) :
    r.den.ann x a ↔ ∃ u, (x, u) ∈ r.entries ∧ annotationId u = a := by
  simp [Rows.den, Rows.onNode, images, image, members]

/-- Any representative of a collected annotation induces the same
structural assertion, including its own recursively nested annotations. -/
theorem Rows.assertions_iff (r : Rows) (original : List Triple) (a : AxiomId) :
    images axiomId (r.assertions original) a ↔ Assertion (.ofList original) r.den a := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨x, xs, p, v, hx, h, rfl⟩ := (r.mem_assertions original b).mp hb
    exact ⟨x, xs, p, v, hx, (on_row ..).mpr ⟨_, h, rfl⟩, rfl⟩
  · rintro ⟨x, xs, p, v, hx, ha, rfl⟩
    obtain ⟨⟨ys, q, w⟩, h, eq⟩ := (on_row ..).mp ha
    obtain ⟨⟨rfl, val⟩, anns⟩ := (annotationId_eq_iff ..).mp eq
    refine ⟨.annotationAssertion ys q (individual x) w,
      (r.mem_assertions original _).mpr ⟨x, ys, q, w, hx, h, rfl⟩, ?_⟩
    simp only [axiomId, anns, val]

theorem Rows.assertions_congr {r s : Rows} {original other : List Triple}
    (g : GraphDen.ofList original = GraphDen.ofList other) (e : r.den = s.den) :
    images axiomId (r.assertions original) = images axiomId (s.assertions other) := by
  funext a
  apply propext
  rw [assertions_iff, assertions_iff, g, e]

theorem Rows.assertions_inert (r : Rows) (original : List Triple) :
    ∀ a ∈ r.assertions original, Inert a := by
  intro a ha
  obtain ⟨_, _, _, _, _, _, rfl⟩ := (r.mem_assertions original a).mp ha
  exact True.intro

/-- After structural disambiguation, these axioms add no constraints
on Direct Semantics interpretations at a fixed vocabulary. -/
theorem Rows.correspond_assertions (r : Rows) (original : List Triple) (P : DS.Ontology) :
    Correspond P (fun a => P a ∨ a ∈ r.assertions original) :=
  correspond_add_inert P (r.assertions_inert original)

#print axioms Rows.assertions_iff
#print axioms Rows.assertions_congr
#print axioms Rows.correspond_assertions

end L4Factoidal.OWL.Mapping.ANN
