/-
Finite test for a proved assignment failure in OWL 2 Mapping to RDF
Graphs, §§3.1–3.2. No missing declaration is inferred from a reader's
failure to find an expression. The proof concerns all parsing orders.
-/
import L4Factoidal.OWL.MappingAssignmentFailure
import L4Factoidal.OWL.MappingDeclarationCheck

namespace L4Factoidal.OWL.Mapping.AssignmentFailureCheck
open L4Factoidal.RDF Struct AssignmentFailure

private instance (xs : List Triple) (t : Triple) : Decidable (t ∈ GraphDen.ofList xs) :=
  inferInstanceAs (Decidable (t ∈ xs))

private instance (xs : List Triple) (k : EntityKind) (i : WfIri) :
    Decidable (AllDecl (.ofList xs) (ofDeclarations []) k i) :=
  decidable_of_iff _ (allDecl_iff xs [] k i)

private instance (xs : List Triple) (u : Term) :
    Decidable (ClassTarget (.ofList xs) (AllDecl (.ofList xs) (ofDeclarations [])) u) := by
  cases u <;> unfold ClassTarget <;> infer_instance

private instance (xs : List Triple) (u : Term) :
    Decidable (DataTarget (.ofList xs) (AllDecl (.ofList xs) (ofDeclarations [])) u) := by
  cases u <;> unfold DataTarget <;> infer_instance

private instance (xs : List Triple) (k : EntityKind) (s : Subject) :
    Decidable (AssignmentFailure.Role (AllDecl (.ofList xs) (ofDeclarations [])) k s) := by
  cases s <;> unfold AssignmentFailure.Role <;> infer_instance

private instance (xs : List Triple) (t : Triple) :
    Decidable (Possible (.ofList xs) (AllDecl (.ofList xs) (ofDeclarations [])) t) := by
  unfold Possible
  infer_instance

private def blocked (upper : List Triple) (t : Triple) : Bool :=
  match t.s with
  | .iri _ => decide (¬ Possible (.ofList upper) (AllDecl (.ofList upper) (ofDeclarations [])) t)
  | .bnode _ => false

private def imports : Triple → Bool
  | ⟨_,p,.iri _⟩ => p == owlImports
  | _ => false

/-- The caller supplies the triples of one document. A positive
answer requires no import edges. A negative answer is inconclusive. -/
def check (ts : List Triple) : Bool :=
  !(ts.any imports) && ts.any (blocked (table6List ts))

private theorem emptyDecl : ofDeclarations [] = fun _ _ => False := by
  funext k i
  simp [ofDeclarations]

theorem check_iff (ts : List Triple) :
    check ts = true ↔
      (∀ x i, (⟨x,owlImports,.iri i⟩ : Triple) ∉ GraphDen.ofList ts) ∧
      Failure (.ofList ts) (fun _ _ => False) := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.any_eq_true]
  apply and_congr
  · constructor
    · exact fun h x i mem => h ⟨⟨x,owlImports,.iri i⟩,mem,by simp [imports]⟩
    · rintro none ⟨⟨x,p,o⟩,mem,ok⟩
      cases o <;> simp only [imports, beq_iff_eq] at ok <;> try contradiction
      subst p
      exact none _ _ mem
  · unfold Failure
    rw [← table6List_eq ts, ← emptyDecl]
    constructor
    · rintro ⟨⟨s,p,o⟩,mem,ok⟩
      cases s with
      | iri i => exact ⟨i,p,o,mem,of_decide_eq_true ok⟩
      | bnode => contradiction
    · rintro ⟨i,p,o,mem,bad⟩
      exact ⟨⟨.iri i,p,o⟩,mem,decide_eq_true bad⟩

theorem check_congr {xs ys : List Triple} (same : GraphDen.ofList xs = GraphDen.ofList ys) :
    check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff, check_iff, same]

theorem sound {ts : List Triple} {fetch : WfIri → Option GraphDen} {ont : StructuralOntology}
    (ok : check ts = true) :
    ¬ Maps fetch (GraphDen.ofList ts) (fun _ _ => False) ont := by
  obtain ⟨none,bad⟩ := (check_iff ts).mp ok
  exact bad.no_maps none

theorem sound_empty {ts : List Triple} {fetch : WfIri → Option GraphDen} {ont : StructuralOntology}
    (ok : check ts = true) :
    ¬ Maps fetch (GraphDen.ofList ts) (ofDeclarations []) ont := by
  rw [emptyDecl]
  exact sound ok

#print axioms check_iff
#print axioms check_congr
#print axioms sound
#print axioms sound_empty
end L4Factoidal.OWL.Mapping.AssignmentFailureCheck
