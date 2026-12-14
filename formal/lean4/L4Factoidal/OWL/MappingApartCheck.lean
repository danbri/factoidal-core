/-
Finite check of standardisation apart in OWL 2 Structural Specification
§§3.4 and 5.6.2. Occurrences are defined by Struct.DL.uses. This client
checks the supplied scoping of anonymous individuals in written axioms.
It does not assign fresh names or impose structural validity conditions.
-/
import L4Factoidal.OWL.AnonymousScope
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct

namespace Anonymous

private def individual : Individual → List String
  | .anon b => [b]
  | .named _ => []

private theorem mem_individual (b : String) (i : Individual) :
    b ∈ individual i ↔ i = .anon b := by
  cases i <;> simp [individual, eq_comm]

private theorem mem_individuals (b : String) (xs : List Individual) :
    b ∈ xs.flatMap individual ↔ Individual.anon b ∈ xs := by
  simp [mem_individual]

private def value : AnnValue → List String
  | .anon b => [b]
  | .iri _ | .lit _ => []

private theorem mem_value (b : String) (v : AnnValue) : b ∈ value v ↔ v = .anon b := by
  cases v <;> simp [value, eq_comm]

private def annotation : Annotation → List String
  | .mk nested _ v => value v ++ nested.flatMap fun a => annotation a

private theorem mem_annotation (b : String) (a : Annotation) :
    b ∈ annotation a ↔ DL.annotationUses b a := by
  induction a using DL.annotationUses.induct with
  | case1 nested p v ih =>
    rw [annotation, DL.annotationUses, List.mem_append, mem_value, List.mem_flatMap]
    simp only [exists_prop]
    exact or_congr Iff.rfl (exists_congr fun a => and_congr_right (ih a))

private def expr : ClassExpr → List String
  | .intersection cs | .union cs => cs.flatMap fun c => expr c
  | .complement c | .someValuesFrom _ c | .allValuesFrom _ c => expr c
  | .oneOf is => is.flatMap individual
  | .hasValue _ i => individual i
  | .minCard _ _ oc | .maxCard _ _ oc | .exactCard _ _ oc =>
    match oc with
    | none => []
    | some c => expr c
  | .cls _ | .hasSelf _ | .dataSomeValuesFrom .. | .dataAllValuesFrom ..
  | .dataHasValue .. | .dataMinCard .. | .dataMaxCard .. | .dataExactCard .. => []

private theorem mem_expr (b : String) (c : ClassExpr) :
    b ∈ expr c ↔ DL.exprUses b c := by
  induction c using DL.exprUses.induct with
  | case1 cs ih | case2 cs ih =>
    rw [expr, DL.exprUses, List.mem_flatMap]
    simp only [exists_prop]
    exact exists_congr fun c => and_congr_right (ih c)
  | case8 _ _ oc ih | case9 _ _ oc ih | case10 _ _ oc ih =>
    cases oc <;> simp [expr, DL.exprUses] at ih ⊢
    exact ih
  | case3 _ ih | case4 _ _ ih | case5 _ _ ih =>
    rw [expr, DL.exprUses]
    exact ih
  | case6 => rw [expr, DL.exprUses, mem_individuals]
  | case7 => rw [expr, DL.exprUses, mem_individual]
  | _ => simp [expr, DL.exprUses]

/-- Enumerate node IDs in a written axiom, including its annotation tree. -/
def labels : Axiom → List String
  | .subClassOf anns c d => anns.flatMap annotation ++ (expr c ++ expr d)
  | .equivalentClasses anns cs | .disjointClasses anns cs | .disjointUnion anns _ cs =>
    anns.flatMap annotation ++ cs.flatMap expr
  | .objectPropertyDomain anns _ c | .objectPropertyRange anns _ c
  | .dataPropertyDomain anns _ c | .hasKey anns c _ _ => anns.flatMap annotation ++ expr c
  | .sameIndividual anns is | .differentIndividuals anns is =>
    anns.flatMap annotation ++ is.flatMap individual
  | .classAssertion anns c i => anns.flatMap annotation ++ (expr c ++ individual i)
  | .objectPropertyAssertion anns _ i j | .negativeObjectPropertyAssertion anns _ i j =>
    anns.flatMap annotation ++ (individual i ++ individual j)
  | .dataPropertyAssertion anns _ i _ | .negativeDataPropertyAssertion anns _ i _ =>
    anns.flatMap annotation ++ individual i
  | .annotationAssertion anns _ i v => anns.flatMap annotation ++ (individual i ++ value v)
  | .declaration anns _ _ | .subObjectPropertyOf anns _ _ | .equivalentObjectProperties anns _
  | .disjointObjectProperties anns _ | .inverseObjectProperties anns _ _
  | .objectPropertyCharacteristic anns _ _ | .subDataPropertyOf anns _ _
  | .equivalentDataProperties anns _ | .disjointDataProperties anns _
  | .dataPropertyRange anns _ _ | .functionalDataProperty anns _
  | .datatypeDefinition anns _ _ | .subAnnotationPropertyOf anns _ _
  | .annotationPropertyDomain anns _ _ | .annotationPropertyRange anns _ _ =>
    anns.flatMap annotation

theorem mem_labels (b : String) (a : Axiom) : b ∈ labels a ↔ DL.uses a b := by
  cases a <;> simp [labels, DL.uses, DL.annotationsUse, mem_annotation, mem_expr,
    mem_individual, mem_value]

end Anonymous

/-- Distinct keys stand for distinct documents. The same key can occur
several times. Only the axioms of the given documents contribute. -/
def apart (keys : List WfIri) (docs : WfIri → Ontology) : Bool :=
  let rows := keys.map fun i => (i, (docs i).axioms.flatMap Anonymous.labels)
  rows.all fun row => rows.all fun other =>
    row.1 == other.1 || row.2.all fun b => !other.2.contains b

variable {keys : List WfIri} {docs : WfIri → Ontology}

private theorem apart_iff_keys :
    apart keys docs = true ↔
      ∀ i ∈ keys, ∀ j ∈ keys, i = j ∨
        ∀ b, (∃ a ∈ (docs i).axioms, DL.uses a b) → ¬ ∃ a ∈ (docs j).axioms, DL.uses a b := by
  simp only [apart, List.all_eq_true, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, List.contains_iff_mem, List.mem_flatMap, Anonymous.mem_labels]

theorem apart_sound (empty : ∀ i, i ∉ keys → (docs i).axioms = []) (h : apart keys docs = true) :
    Imports.Apart DL.uses (fun i => (docs i).written.axioms) := by
  intro i j a d b ha hd ua ud
  have incl {i : WfIri} {a : Axiom} (e : a ∈ (docs i).axioms) : i ∈ keys := by
    apply Decidable.byContradiction
    intro outside
    simp [empty i outside] at e
  exact (apart_iff_keys.mp h i (incl ha) j (incl hd)).resolve_right fun sep =>
    sep b ⟨a,ha,ua⟩ ⟨d,hd,ud⟩

theorem apart_complete (keys : List WfIri)
    (h : Imports.Apart DL.uses (fun i => (docs i).written.axioms)) : apart keys docs = true := by
  apply apart_iff_keys.mpr
  intro i _ j _
  by_cases e : i = j
  · exact .inl e
  · right
    rintro b ⟨a,ha,ua⟩ ⟨d,hd,ud⟩
    exact e (h i j a d b ha hd ua ud)

theorem apart_iff (empty : ∀ i, i ∉ keys → (docs i).axioms = []) :
    apart keys docs = true ↔ Imports.Apart DL.uses (fun i => (docs i).written.axioms) :=
  ⟨apart_sound empty, apart_complete keys⟩

#print axioms Anonymous.mem_labels
#print axioms apart_iff

end L4Factoidal.OWL.Mapping
