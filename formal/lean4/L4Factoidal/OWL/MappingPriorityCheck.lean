/-
OWL 2 Mapping to RDF Graphs, second edition, §§3.2.4–3.2.5.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

Conservative tests for the finite reader. They discharge two global
preconditions on the remaining graph independently of axiom selection.
Rejecting a lone type marker does not establish a complete rule match.
-/
import L4Factoidal.OWL.MappingAxioms
import L4Factoidal.OWL.MappingAnnotationCheck

namespace L4Factoidal.OWL.Mapping.Match
open L4Factoidal.RDF Struct Struct.Structural

private def noFrameMarker (t : Triple) : Bool :=
  match t.s with
  | .bnode _ => !(t.p == rdfType && t.o == .iri owlAxiom)
  | .iri _ => true

private def noDirect (s : ANN.Rows) (t : Triple) : Bool :=
  match Axioms.carrier t with
  | none => true
  | some x => (s.onNode x).isEmpty

/-- Every Table 17 match uses an owl:Axiom marker. The four
direct productions have priority only with a nonempty ANN set. -/
def quiet (s : ANN.Rows) (xs : List Triple) : Bool :=
  xs.all fun t => noFrameMarker t && noDirect s t

variable {s : ANN.Rows} {xs : List Triple}

theorem quiet_no_frame (ok : quiet s xs = true) (t : Triple) :
    ¬ ∃ b, Reifies (.ofList xs) owlAxiom b t := by
  rintro ⟨b, h⟩
  have marker := ((reifies_iff ..).mp h).1
  have free := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ marker)).1
  simp [noFrameMarker] at free

theorem quiet_direct {t : Triple} {x : Subject} (ok : quiet s xs = true)
    (mem : t ∈ xs) (carrier : Axioms.carrier t = some x) : s.onNode x = [] := by
  have free := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)).2
  simpa [noDirect, carrier] using free

private theorem direct_carrier {n : Axioms.Pattern} {x : Subject}
    (direct : n.direct = some x) : Axioms.carrier n.row.main = some x := by
  obtain ⟨u, hu, eq⟩ := Option.bind_eq_some_iff.mp direct
  split at eq <;> first | exact hu.trans eq | contradiction

theorem quiet_sound (ok : quiet s xs = true) (a : Assignments) :
    ∀ n, Axioms.Matches a (.ofList xs) n → ¬ n.annotated s.den.ann := by
  intro n h
  cases direct : n.direct with
  | none =>
    have via := h.2.1
    rw [direct, Axioms.Via] at via
    have source := (via.resolve_left fun ⟨b, reif, _⟩ =>
      quiet_no_frame ok _ ⟨b, reif⟩).2
    simp [Axioms.Pattern.annotated, direct, source]
  | some x =>
    have empty := quiet_direct ok h.removes.1 (direct_carrier direct)
    simp [Axioms.Pattern.annotated, direct, ANN.Rows.den, empty, images, image, members]

/-- Table 11 requires an undefined slot and a named property as
operand. A second inverseOf edge may be an axiom after assignment. -/
private def inverseEnabled (a : Assignments) (b : BNodeId) (i : WfIri) : Bool :=
  (a.OPE (.bnode b)).isNone && match a.OPE (.iri i) with
    | some (.prop _) => true
    | _ => false

private def expressionMarker (a : Assignments) : Triple → Bool
  | ⟨.bnode b, p, .iri i⟩ =>
    (p == rdfType && (i == owlClass || i == owlRestriction ||
      i == rdfsDatatype || i == owlDataRange)) ||
    (p == owlInverseOf && inverseEnabled a b i)
  | _ => false

/-- All class and data range rules have a necessary type marker
on a blank node. IRI declarations of the same types may remain. -/
def noExpressions (a : Assignments) (xs : List Triple) : Bool :=
  xs.all fun t => !expressionMarker a t

theorem noExpressions_sound {a : Assignments} {xs : List Triple} (ok : noExpressions a xs = true) :
    Expressions.Exhausted a (.ofList xs) := by
  intro f a' rule sub
  have free (t) (ht : t ∈ f) := List.all_eq_true.mp ok t (sub ht)
  cases rule with
  | inverse h =>
    cases h with
    | inverse fresh known =>
      have e := free _ (Eq.refl _)
      simp [expressionMarker, inverseEnabled, fresh, known] at e
  | data h =>
    rcases h.typed with ht | ht <;> have e := free _ ht <;>
      simp [expressionMarker, typeTriple] at e
  | cls h =>
    rcases h.type_mem with ht | ht <;> have e := free _ ht <;>
      simp [expressionMarker, typeTriple] at e

private theorem all_congr {ys : List Triple} (same : GraphDen.ofList xs = .ofList ys)
    (f : Triple → Bool) : xs.all f = ys.all f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, GraphDen.ofList_eq_iff.mp same]

theorem quiet_congr {ys : List Triple} (same : GraphDen.ofList xs = .ofList ys)
    (r : ANN.Rows) : quiet r xs = quiet r ys := all_congr same _

theorem noExpressions_congr {ys : List Triple} (same : GraphDen.ofList xs = .ofList ys)
    (a : Assignments) : noExpressions a xs = noExpressions a ys := all_congr same _

#print axioms quiet_no_frame
#print axioms quiet_direct
#print axioms quiet_sound
#print axioms noExpressions_sound
#print axioms quiet_congr
#print axioms noExpressions_congr

end L4Factoidal.OWL.Mapping.Match
