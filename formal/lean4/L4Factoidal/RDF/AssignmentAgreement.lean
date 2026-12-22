/-
RDF simple interpretations and blank-node locality. Agreement on
the labels of each triple suffices, including those of embedded
triple terms. The graph itself need not have a finite presentation.
-/
import L4Factoidal.RDF.Interpretation

namespace L4Factoidal.RDF

/-! ## Blank-node locality

Satisfaction depends only on the assignment's values at the blank-node
labels the graph actually mentions. Needed by any argument that
combines two graphs' assignments. -/

def subjectBnodes : Subject → List BNodeId
  | .iri _ => []
  | .bnode b => [b]

def termBnodes : Term → List BNodeId
  | .iri _ => []
  | .bnode b => [b]
  | .literal _ => []
  | .tripleTerm s _ o => subjectBnodes s ++ termBnodes o

def tripleBnodes (t : Triple) : List BNodeId := subjectBnodes t.s ++ termBnodes t.o

def AssignmentsAgreeOn (i : Interp) (bs : List BNodeId)
    (a1 a2 : BnodeAssignment i.idom) : Prop := ∀ b ∈ bs, a1 b = a2 b

theorem denot_subject_agree (i : Interp) {a1 a2 : BnodeAssignment i.idom} {s : Subject}
    (h : AssignmentsAgreeOn i (subjectBnodes s) a1 a2) :
    denotSubject i a1 s = denotSubject i a2 s := by
  cases s with
  | iri _ => rfl
  | bnode b => exact h b (List.mem_singleton.mpr rfl)

theorem denot_term_agree (i : Interp) {a1 a2 : BnodeAssignment i.idom} :
    ∀ {t : Term}, AssignmentsAgreeOn i (termBnodes t) a1 a2 →
      denotTerm i a1 t = denotTerm i a2 t
  | .iri _, _ => rfl
  | .bnode b, h => h b (List.mem_singleton.mpr rfl)
  | .literal _, _ => rfl
  | .tripleTerm s _ o, h => by
      simp only [denotTerm]
      rw [denot_subject_agree i (fun b hb => h b (List.mem_append_left _ hb)),
          denot_term_agree i (fun b hb => h b (List.mem_append_right _ hb))]

theorem tripleHolds_agree (i : Interp) {a1 a2 : BnodeAssignment i.idom} {t : Triple}
    (h : AssignmentsAgreeOn i (tripleBnodes t) a1 a2) :
    TripleHolds i a1 t ↔ TripleHolds i a2 t := by
  simp only [TripleHolds,
    denot_subject_agree i (fun b hb => h b (List.mem_append_left _ hb)),
    denot_term_agree i (fun b hb => h b (List.mem_append_right _ hb))]

def GraphDen.Mentions (g : GraphDen) (b : BNodeId) : Prop :=
  ∃ t ∈ g, b ∈ tripleBnodes t

theorem GraphDen.holdsAll_agree {i : Interp} {a₁ a₂ : BnodeAssignment i.idom} {g : GraphDen}
    (agree : ∀ b, g.Mentions b → a₁ b = a₂ b) :
    HoldsAll i a₁ g ↔ HoldsAll i a₂ g := by
  have each (t : Triple) (ht : t ∈ g) : TripleHolds i a₁ t ↔ TripleHolds i a₂ t :=
    tripleHolds_agree i (fun b hb => agree b ⟨t,ht,hb⟩)
  exact ⟨fun h t ht => (each t ht).mp (h t ht),fun h t ht => (each t ht).mpr (h t ht)⟩

#print axioms tripleHolds_agree
#print axioms GraphDen.holdsAll_agree
end L4Factoidal.RDF
