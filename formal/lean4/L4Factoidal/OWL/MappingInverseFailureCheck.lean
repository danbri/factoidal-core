/-
OWL 2 reverse mapping (2012), §§3.1.2 and 3.2.
A sufficient test for an unconsumable owl:ObjectProperty type on a
blank node, including an inverse expression in a property chain.
-/
import L4Factoidal.OWL.MappingInverseFailure
import L4Factoidal.OWL.MappingInputFailure
import L4Factoidal.OWL.MappingDeclarationCheck

namespace L4Factoidal.OWL.Mapping.InverseFailureCheck
open L4Factoidal.RDF InverseFailure

private def typed : Triple → Bool
  | ⟨.bnode _,p,.iri k⟩ => p == rdfType && k == owlObjectProperty
  | _ => false

private def imports : Triple → Bool
  | ⟨_,p,.iri _⟩ => p == owlImports
  | _ => false

private def blocked (upper : List Triple) : Bool :=
  !(allDecl upper [] .cls owlObjectProperty) &&
  (!(allDecl upper [] .objectProperty rdfType) && !(allDecl upper [] .annotationProperty rdfType))

/-- Test the type triple independently of the inverse edge. An IRI
import or an alternative assignment makes this test inconclusive. -/
def check (xs : List Triple) : Bool :=
  !(xs.any imports) && (xs.any typed && blocked (table6List xs))

private theorem emptyDecl : ofDeclarations [] = fun _ _ => False := by
  funext k i
  simp [ofDeclarations]

theorem check_iff (xs : List Triple) :
    check xs = true ↔
      (∀ x i, (⟨x,owlImports,.iri i⟩ : Triple) ∉ GraphDen.ofList xs) ∧
      Failure (.ofList xs) (fun _ _ => False) := by
  simp only [check,blocked,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,List.any_eq_true,allDecl_iff,emptyDecl,table6List_eq,Failure,Blocked]
  apply and_congr
  · constructor
    · exact fun h x i mem => h ⟨⟨x,owlImports,.iri i⟩,mem,by simp [imports]⟩
    · rintro none ⟨⟨x,p,o⟩,mem,ok⟩
      cases o <;> simp only [imports,beq_iff_eq] at ok <;> try contradiction
      subst p
      exact none _ _ mem
  · refine and_congr ?_ Iff.rfl
    constructor
    · rintro ⟨⟨s,p,o⟩,mem,ok⟩
      cases s <;> cases o <;> try contradiction
      simp only [typed,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨_,mem⟩
    · rintro ⟨b,mem⟩
      exact ⟨typeTriple (.bnode b) owlObjectProperty,mem,by simp [typed,typeTriple]⟩

theorem check_congr {xs ys : List Triple} (eq : GraphDen.ofList xs = .ofList ys) :
    check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff,check_iff,eq]

theorem sound {Id : Type} {d : RdfInput Id} {xs : List Triple}
    (read : d.fetch d.start = some (GraphDen.ofList xs)) (ok : check xs = true) :
    d.PopulationFailure := by
  obtain ⟨absent,bad⟩ := (check_iff xs).mp ok
  exact RdfInput.PopulationFailure.of_no_imports read absent fun _ => bad.no_maps absent

#print axioms check_iff
#print axioms check_congr
#print axioms sound
end L4Factoidal.OWL.Mapping.InverseFailureCheck
