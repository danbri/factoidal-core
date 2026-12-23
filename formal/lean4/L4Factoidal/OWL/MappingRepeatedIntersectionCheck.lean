/-
Finite recognition of RepeatedIntersection.Shape. Follow exactly two
cells, so even a cyclic candidate requires only a fixed number of scans.
The input enumerates a graph in one blank-node scope.
-/
import L4Factoidal.OWL.MappingRepeatedIntersection
import L4Factoidal.OWL.MappingListCheck

namespace L4Factoidal.OWL.Mapping.RepeatedIntersectionCheck
open L4Factoidal.RDF RepeatedIntersection ListCheck

private def blank : Term → Option BNodeId
  | .bnode b => some b
  | _ => none

private theorem blank_iff {o : Option Term} {b : BNodeId} :
    o.bind blank = some b ↔ o = some (.bnode b) := by
  cases o with
  | none => simp
  | some t => cases t <;> simp [blank]

private theorem subject_iff {o : Option Term} {x : Subject} :
    o.bind Term.toSubject? = some x ↔ o = some x.toTerm := by
  cases o with
  | none => simp
  | some t => cases t <;> cases x <;> simp [Term.toSubject?, Subject.toTerm]

private def allowed (xs : List Triple) (b head : BNodeId) : Bool :=
  xs.all fun t => decide (t.s = .bnode b →
    (t.p = rdfType ∧ t.o = .iri owlClass) ∨ (t.p = owlIntersectionOf ∧ t.o = .bnode head))

private theorem allowed_iff {xs : List Triple} {b head : BNodeId} :
    allowed xs b head = true ↔ ∀ p o, (⟨.bnode b,p,o⟩ : Triple) ∈ GraphDen.ofList xs →
      (p = rdfType ∧ o = .iri owlClass) ∨ (p = owlIntersectionOf ∧ o = .bnode head) := by
  simp only [allowed, List.all_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h p o mem => h _ mem rfl
  · rintro h ⟨s,p,o⟩ mem rfl
    exact h p o mem

/-- Check for two distinct list cells with the same subject-valued member. -/
def check (xs : List Triple) (b : BNodeId) : Bool :=
  ((slot xs b owlIntersectionOf).bind blank).any fun head =>
    allowed xs b head && (((slot xs head rdfRest).bind blank).any fun tail =>
      decide (head ≠ tail) && decide (slot xs tail rdfRest = some (.iri rdfNil)) &&
        (((slot xs head rdfFirst).bind Term.toSubject?).any fun x =>
          decide (slot xs tail rdfFirst = some x.toTerm)))

/-- Refinement.
Says: the finite test recognizes precisely the specified local graph shape.
Does not say: this local condition decides whether the graph maps to OWL 2 DL. -/
theorem check_iff (xs : List Triple) (b : BNodeId) :
    check xs b = true ↔ ∃ head tail x, Shape (.ofList xs) b head tail x := by
  simp only [check, Option.any_eq_true, blank_iff, subject_iff, Bool.and_eq_true,
    decide_eq_true_eq, slot_iff, allowed_iff]
  constructor
  · rintro ⟨head,⟨edge,_⟩,only,tail,⟨rest,r⟩,⟨fresh,last,d⟩,x,⟨first,a⟩,second,c⟩
    exact ⟨head,tail,x,edge,only,exact_of_edges fresh first rest second last a r c d⟩
  · rintro ⟨head,tail,x,shape⟩
    have unique : FunctionalAt (.ofList xs) b owlIntersectionOf := by
      have eq (o : Term) (m : (⟨.bnode b,owlIntersectionOf,o⟩ : Triple) ∈ GraphDen.ofList xs) :
          o = .bnode head :=
        ((shape.only _ _ m).resolve_left fun h => (by decide : owlIntersectionOf ≠ rdfType) h.1).2
      exact fun u v hu hv => (eq u hu).trans (eq v hv).symm
    have fresh : head ≠ tail := by
      have distinct : [head,tail].Nodup := shape.exactList.1.distinct
      simpa using distinct
    have footprint := ListFootprint.cons head x.toTerm
      (ListFootprint.cons tail x.toTerm .nil (by simp [Collection.empty]))
      (by simp [Collection.empty, Collection.cons, fresh])
    have sub := footprint.least shape.exactList.1
    have a := shape.exactList.2 head (by simp)
    have d := shape.exactList.2 tail (by simp)
    exact ⟨head,⟨shape.edge,unique⟩,shape.only,tail,⟨sub (.inl (.inr rfl)),a.2⟩,
      ⟨fresh,sub (.inr (.inl (.inr rfl))),d.2⟩,x,⟨sub (.inl (.inl rfl)),a.1⟩,
      sub (.inr (.inl (.inl rfl))),d.1⟩

/-- Invariance.
Says: reordering and duplicate triples do not change this decision.
Does not say: arbitrary renamings preserve the decision for a fixed node. -/
theorem check_congr {xs ys : List Triple} (eq : GraphDen.ofList xs = .ofList ys)
    (b : BNodeId) : check xs b = check ys b := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff, check_iff, eq]

#print axioms check_iff
#print axioms check_congr

end L4Factoidal.OWL.Mapping.RepeatedIntersectionCheck
