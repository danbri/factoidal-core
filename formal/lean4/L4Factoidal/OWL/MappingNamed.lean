/-
OWL 2 Mapping to RDF Graphs §3. A useful sufficient condition after
Table 10 is a graph with only IRI subjects where each triple can be
matched by a single-triple Table 16 production. These lemmas discharge
expression exhaustion and the global priority condition in that case.
-/
import L4Factoidal.OWL.MappingSpec

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct Struct.Structural

def NamedSubjects (g : GraphDen) : Prop :=
  ∀ t ∈ g, ∃ i, t.s = .iri i

namespace NamedSubjects
variable {g : GraphDen} (h : NamedSubjects g)
include h

theorem excludes (b : BNodeId) (p : WfIri) (o : Term) :
    (⟨.bnode b, p, o⟩ : Triple) ∉ g := by
  intro e
  obtain ⟨_,eq⟩ := h _ e
  cases eq

theorem separate : SeparateLists g := by
  intro _ _ _ _ _ _ p _
  cases p with
  | nil => exact .inr (by simp [Collection.Apart, Collection.empty])
  | cons first _ _ _ => exact False.elim (h.excludes _ _ _ first)

theorem exhausted (a : Assignments) : Expressions.Exhausted a g := by
  intro f a' rule sub
  cases rule with
  | inverse pat =>
    cases pat
    exact h.excludes _ _ _ (sub (Eq.refl _))
  | data pat =>
    rcases pat.typed with hx | hx <;> exact h.excludes _ _ _ (sub hx)
  | cls pat =>
    rcases pat.type_mem with hx | hx <;> exact h.excludes _ _ _ (sub hx)

open Axioms

theorem noCarrier {t : Triple} (m : t ∈ g) : carrier t = none := by
  obtain ⟨_,e⟩ := h _ m
  simp [carrier, e]

theorem plain {t : Triple} (m : t ∈ g) {x : Option Subject} :
    Source g t x ↔ x = none := by
  have no : ∀ b, ¬ Reifies g owlAxiom b t := fun b r =>
    h.excludes _ _ _ ((reifies_iff ..).mp r).1
  simp [Source, Via, h.noCarrier m, no]

theorem via {m : Pattern} (mem : m.row.main ∈ g) :
    Via g m.row.main m.direct m.source ↔ m.source = none := by
  rw [← h.plain mem, Source]
  simp [Pattern.direct, h.noCarrier mem]

theorem next {a : Assignments} {r : Occurrence} (ann : ANN.Store) (mem : r.main ∈ g)
    (body : Binary a r) : Next a ann g ⟨r, ∅, none⟩ := by
  refine ⟨⟨.inl ⟨body,rfl⟩, (h.via (m := ⟨r, ∅, none⟩) mem).mpr rfl, ?_⟩, .inr ?_⟩
  · intro u hu
    rcases hu with rfl | hu | hu
    · exact mem
    · exact False.elim hu
    · simp [Pattern.extra] at hu
  · intro m match_
    have main := match_.removes.1
    simp [Pattern.annotated, Pattern.direct, h.noCarrier main, (h.via (m := m) main).mp match_.2.1]

/-- One legal global step. The tail of the run is on a graph from
which every occurrence of the chosen triple has been removed. -/
theorem prepend {a : Assignments} {r : Occurrence} {ann : ANN.Store} {xs : Result}
    {tail : GraphDen} (mem : r.main ∈ g) (body : Binary a r)
    (eq : remove g {r.main} = tail) (more : Run a ann tail xs ∅) :
    Run a ann g (insertId (axiomId r.body) xs) ∅ := by
  let m : Pattern := ⟨r,∅,none⟩
  have foot : m.triples = {r.main} := by
    apply GraphDen.ext
    intro u
    simp [m, Pattern.triples, Pattern.extra]
  have id : m.result ann = axiomId r.body := by
    have empty : get ann none = images annotationId [] := by
      funext x
      simp [Axioms.get,images,image,members]
    simp only [m, Pattern.result, empty, ← axiomId_decorate, ← body.unannotated, decorate_self]
  rw [← id]
  apply Run.step (h.next ann mem body)
  change Run a ann (remove g m.triples) xs ∅
  rw [foot,eq]
  exact more

#print axioms separate
#print axioms exhausted
#print axioms plain
#print axioms next
#print axioms prepend
end NamedSubjects
end L4Factoidal.OWL.Mapping
