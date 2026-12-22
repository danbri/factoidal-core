/-
Finite proof test for list triples which cannot be consumed by the
OWL 2 reverse mapping (2012), Tables 3 and 5 and §§3.2.2–3.2.5.
A successful check rules out all derivations for an import-free root.
-/
import L4Factoidal.OWL.MappingListTypeFailure
import L4Factoidal.OWL.MappingDeclarationCheck

namespace L4Factoidal.OWL.Mapping.ListTypeFailureCheck
open L4Factoidal.RDF Struct ListTypeFailure

private instance (xs : List Triple) (s : Subject) (p : WfIri) :
    Decidable (NodeEdge (.ofList xs) s p) := by
  unfold NodeEdge
  change Decidable (∃ t ∈ xs, t.s = s ∧ t.p = p ∧ t.o.toSubject?.isSome)
  infer_instance

private instance (xs : List Triple) (k : EntityKind) (i : WfIri) :
    Decidable (AllDecl (.ofList xs) (ofDeclarations []) k i) :=
  decidable_of_iff _ (allDecl_iff xs [] k i)

private instance (xs ys : List Triple) (b : BNodeId) (p k : WfIri) :
    Decidable (Blocked (.ofList xs) (AllDecl (.ofList ys) (ofDeclarations [])) b p k) := by
  unfold Blocked Shape
  infer_instance

private def blocked (ts upper : List Triple) : Triple → Bool
  | ⟨.bnode b,p,.iri k⟩ =>
    decide (Blocked (.ofList ts) (AllDecl (.ofList upper) (ofDeclarations [])) b p k)
  | _ => false

private def imports : Triple → Bool
  | ⟨_,p,.iri _⟩ => p == owlImports
  | _ => false

/-- The caller supplies the triples of one document. A positive
answer requires no import edges. A negative answer is inconclusive. -/
def check (ts : List Triple) : Bool :=
  !(ts.any imports) && ts.any (blocked ts (table6List ts))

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
      cases s <;> cases o <;> try contradiction
      exact ⟨_,_,_,mem,of_decide_eq_true ok⟩
    · rintro ⟨b,p,k,mem,bad⟩
      exact ⟨⟨.bnode b,p,.iri k⟩,mem,decide_eq_true bad⟩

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
end L4Factoidal.OWL.Mapping.ListTypeFailureCheck
