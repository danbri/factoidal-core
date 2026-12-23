/-
A sufficient obstruction to CP 1–5, using the ordinary Table 5
reading. Imported declarations can change the result. This finite
client therefore requires an import-free input.
-/
import L4Factoidal.OWL.MappingClassFailure
import L4Factoidal.OWL.MappingDeclarationCheck
import L4Factoidal.OWL.MappingInputFailure

namespace L4Factoidal.OWL.Mapping.ClassFailureCheck
open L4Factoidal.RDF ClassFailure

private def blocked (xs : List Triple) : Triple → Bool
  | ⟨.iri _,p,.iri c⟩ => p == rdfType && !(markers.contains c ||
      allDecl xs [] .cls c || allDecl xs [] .objectProperty rdfType ||
      allDecl xs [] .annotationProperty rdfType)
  | _ => false

def check (xs : List Triple) : Bool :=
  (xs.all fun t => t.p != owlImports) && xs.any (blocked (table6List xs))

theorem check_iff (xs : List Triple) :
    check xs = true ↔ (∀ t ∈ GraphDen.ofList xs, t.p ≠ owlImports) ∧
      Failure (.ofList xs) (fun _ _ => False) := by
  have empty : ofDeclarations [] = fun _ _ => False := by
    funext k i
    simp [ofDeclarations]
  simp only [check, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, GraphDen.mem_ofList,
    List.any_eq_true]
  apply and_congr_right'
  unfold Failure
  rw [← table6List_eq xs,← empty]
  constructor
  · rintro ⟨⟨s,p,o⟩,mem,ok⟩
    cases s <;> cases o <;> try contradiction
    simp only [blocked,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
      Bool.or_eq_true,List.contains_iff_mem,allDecl_iff] at ok
    obtain ⟨rfl,no⟩ := ok
    exact ⟨_,_,mem,by simpa only [Possible,or_assoc] using no⟩
  · rintro ⟨i,c,mem,bad⟩
    refine ⟨typeTriple (.iri i) c,mem,?_⟩
    simpa only [typeTriple,blocked,Bool.and_eq_true,beq_iff_eq,true_and,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,Bool.or_eq_true,List.contains_iff_mem,allDecl_iff,Possible,or_assoc] using bad

theorem check_congr {xs ys : List Triple} (eq : GraphDen.ofList xs = .ofList ys) :
    check xs = check ys := by
  rw [Bool.eq_iff_iff,check_iff,check_iff,eq]

theorem sound {Id : Type} {d : RdfInput Id} {xs : List Triple}
    (read : d.fetch d.start = some (GraphDen.ofList xs)) (ok : check xs = true) :
    d.PopulationFailure := by
  obtain ⟨no,bad⟩ := (check_iff xs).mp ok
  have absent : ∀ x i, (⟨x,owlImports,.iri i⟩ : Triple) ∉ GraphDen.ofList xs :=
    fun _ _ mem => no _ mem rfl
  exact RdfInput.PopulationFailure.of_no_imports read absent
    fun _ maps => bad.no_parses ((Maps.no_imports absent).mp maps)

#print axioms check_iff
#print axioms check_congr
#print axioms sound
end L4Factoidal.OWL.Mapping.ClassFailureCheck
