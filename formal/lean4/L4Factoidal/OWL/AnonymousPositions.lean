/-
OWL 2 Structural Specification §11.2, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

Decide the position restrictions on anonymous individuals in the
supplied axioms. The forest, edge uniqueness and named attachment
requirements on positive object assertions are separate conditions.
-/
import L4Factoidal.OWL.GlobalAnonymous
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.AnonymousPositions
open Struct Struct.Structural Struct.DL Struct.DL.Anon

private def named : Individual → Bool
  | .named _ => true
  | .anon _ => false

private theorem named_iff (i : Individual) : named i = true ↔ Named i := by
  cases i <;> simp [named, Named]

private theorem all_images {α β : Type} (f : α → β) (xs : List α) (P : β → Prop) :
    (∀ y, images f xs y → P y) ↔ ∀ x ∈ xs, P (f x) := by
  constructor
  · exact fun h x hx => h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

/-! ## Annotations on the four restricted axiom kinds -/

private def value : AnnValue → Bool
  | .anon _ => false
  | .iri _ | .lit _ => true

private def tree : Annotation → Bool
  | .mk anns _ v => value v && (anns.map fun a => tree a).all id

private def TreeOK : AnnotationId → Prop :=
  Arity.AllNodes (Arity.node annotationView)
    (fun head _ => match head.2 with | .anon _ => False | .iri _ | .lit _ => True)

private theorem tree_iff (a : Annotation) : tree a = true ↔ TreeOK (annotationId a) := by
  induction a using tree.induct with
  | case1 anns p v ih =>
    rw [tree, Bool.and_eq_true, TreeOK, Arity.allNodes_iff]
    apply and_congr
    · cases v with
      | anon _ => exact iff_of_false Bool.false_ne_true id
      | iri _ | lit _ => exact iff_of_true rfl trivial
    · change _ ↔ ∀ x, images annotationId anns x → TreeOK x
      rw [all_images]
      simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, id_eq]
      exact forall_congr' fun a => forall_congr' fun ha => ih a ha

private theorem annotations_iff (anns : List Annotation) :
    anns.all tree = true ↔ NoAnonAnnotations (images annotationId anns) := by
  change _ ↔ ∀ a, images annotationId anns a → TreeOK a
  simp only [List.all_eq_true, all_images, tree_iff]

/-! ## Arbitrarily nested class expressions -/

private def expr : ClassExpr → Bool
  | .intersection cs | .union cs => (cs.map fun c => expr c).all id
  | .complement c | .someValuesFrom _ c | .allValuesFrom _ c => expr c
  | .minCard _ _ (some c) | .maxCard _ _ (some c) | .exactCard _ _ (some c) => expr c
  | .oneOf is => is.all named
  | .hasValue _ i => named i
  | .cls _ | .hasSelf _ | .minCard _ _ none | .maxCard _ _ none | .exactCard _ _ none
  | .dataSomeValuesFrom .. | .dataAllValuesFrom .. | .dataHasValue ..
  | .dataMinCard .. | .dataMaxCard .. | .dataExactCard .. => true

private theorem expr_iff (c : ClassExpr) :
    expr c = true ↔ Position.InClass ClassPositions (classId c) := by
  induction c using expr.induct with
  | case1 cs ih | case2 cs ih =>
    rw [Position.inClass_iff]
    simp only [expr, classView, ClassPositions, true_and, members, List.all_eq_true,
      List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, id_eq]
    exact forall_congr' fun d => forall_congr' fun hd => ih d hd
  | _ =>
    rw [Position.inClass_iff]
    simp [expr, classView, ClassPositions, members, named_iff, *]

private theorem named_class (i : RDF.WfIri) : Position.InClass ClassPositions (classId (.cls i)) :=
  (expr_iff _).mp (by rw [expr])

/-- Both editions forbid anonymous individuals anywhere in these
four axiom forms, including in their nested annotations. -/
def body : Axiom → Bool
  | .sameIndividual anns is | .differentIndividuals anns is => anns.all tree && is.all named
  | .negativeObjectPropertyAssertion anns _ i j => anns.all tree && named i && named j
  | .negativeDataPropertyAssertion anns _ i _ => anns.all tree && named i
  | _ => true

theorem body_iff (a : Axiom) : body a = true ↔ AxiomPositions (axiomId a) := by
  cases a <;> simp only [body,Bool.and_eq_true,← annotations_iff,List.all_eq_true,
    named_iff,axiomId,AxiomPositions,members,and_assoc,eq_self]

/-- The second edition also constrains nested class expressions.
The subject of a ClassAssertion remains unrestricted. -/
private def classes : Axiom → Bool
  | .subClassOf _ c d => expr c && expr d
  | .equivalentClasses _ cs | .disjointClasses _ cs | .disjointUnion _ _ cs => cs.all expr
  | .objectPropertyDomain _ _ c | .objectPropertyRange _ _ c | .dataPropertyDomain _ _ c
  | .hasKey _ c _ _ | .classAssertion _ c _ => expr c
  | _ => true

private def allowed (a : Axiom) : Bool := body a && classes a

private theorem allowed_iff (a : Axiom) : allowed a = true ↔ Positions (axiomId a) := by
  rw [allowed,Bool.and_eq_true,body_iff,Positions]
  apply and_congr Iff.rfl
  cases a <;> simp only [classes,Bool.and_eq_true,List.all_eq_true,expr_iff,
    axiomId,Position.EveryClass,all_images,named_class,true_and,eq_self]

def check (o : Ontology) : Bool := o.axioms.all allowed

theorem check_iff (o : Ontology) :
    check o = true ↔ ∀ a, (ontologyId o.written).axioms a → Positions a := by
  rw [check, List.all_eq_true]
  constructor
  · rintro h _ ⟨a, mem, rfl⟩
    exact (allowed_iff a).mp (h a mem)
  · exact fun h a mem => (allowed_iff a).mpr (h _ ⟨a, mem, rfl⟩)

theorem check_congr {p q : Ontology}
    (same : (ontologyId p.written).axioms = (ontologyId q.written).axioms) :
    check p = check q := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff, check_iff, same]

#print axioms body_iff
#print axioms check_iff
#print axioms check_congr
end L4Factoidal.OWL.AnonymousPositions
