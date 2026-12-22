/-
A concrete witness for OWL 2 Direct Semantics §§2.2–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

This sufficient test assumes the supplied axioms form the entire,
already disambiguated and standardised axiom closure. Vocabulary and
grammar checks are separate. A rejected shape gives no verdict.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.EmptyWitness
open L4Factoidal.RDF Struct DS

variable {V : Type} {D : DatatypeMap V} (v : Vocabulary D)

/-- Distinct individuals denote distinct objects in this particular
model. Ordinary classes and properties are empty. Every datatype
value embeds into the data domain, which also contains `none`. -/
def interpretation : Interpretation v Individual (Option V) where
  objNonempty := ⟨.anon ""⟩
  defaultData := none
  embed := some
  injective _ _ := Option.some.inj
  cls c _ := c = thing
  obj p _ _ := p = topObject
  dp d _ _ := d = topData
  named := .named
  anonymous := .anon
  datatype t w := t = rdfsLiteral ∨ ∃ a, D.space t a ∧ some a = w
  isNamed i := ∃ n, i = .named n
  thing _ := rfl
  nothing _ := by decide
  topObject _ _ := rfl
  bottomObject _ _ := by decide
  topData _ _ := rfl
  bottomData _ _ := by decide
  literalTop _ := .inl rfl
  agrees t ht w := by
    have ne : t ≠ rdfsLiteral := fun h => D.excludesLiteral (h ▸ ht)
    exact or_iff_right ne
  named_mem i _ := ⟨i, rfl⟩

private def vacant : ObjPropExpr → Bool
  | .prop p | .inverse p => p != topObject

private def emptyPart : ClassExpr → Bool
  | .cls c => c != thing
  | .someValuesFrom p _ | .hasSelf p | .hasValue p _ => vacant p
  | .dataSomeValuesFrom ds _ => ds.any (· != topData)
  | .dataHasValue d _ => d != topData
  | _ => false

-- One empty conjunct suffices independently of the other descriptions.
-- For unions every operand must be empty in the proposed interpretation.
private def emptyClass : ClassExpr → Bool
  | .intersection cs => cs.any emptyPart
  | .union cs => cs.all emptyPart
  | c => emptyPart c

private def fullClass : ClassExpr → Bool
  | .cls c => c == thing
  | .complement c => emptyClass c
  | .allValuesFrom p _ => vacant p
  | _ => false

private def characteristic : ObjPropChar → ObjPropExpr → Bool
  | .reflexive, p => !vacant p
  | .symmetric, _ | .transitive, _ => true
  | _, p => vacant p

/-- Each accepted axiom holds in the same interpretation. -/
private def accepts : Axiom → Bool
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => true
  | .subClassOf _ a b => emptyClass a || fullClass b
  | .equivalentClasses _ cs | .disjointClasses _ cs => cs.all emptyClass
  | .disjointUnion _ c cs => c != thing && cs.all emptyClass
  | .subObjectPropertyOf _ sub sup => (Structural.subOperands sub).any vacant || !vacant sup
  | .equivalentObjectProperties _ ps | .disjointObjectProperties _ ps => ps.all vacant
  | .inverseObjectProperties _ p q => vacant p && vacant q
  | .objectPropertyDomain _ p _ | .objectPropertyRange _ p _ => vacant p
  | .objectPropertyCharacteristic _ ch p => characteristic ch p
  | .subDataPropertyOf _ p _ | .dataPropertyDomain _ p _ | .dataPropertyRange _ p _
  | .functionalDataProperty _ p => p != topData
  | .equivalentDataProperties _ ps | .disjointDataProperties _ ps => ps.all (· != topData)
  | .hasKey _ c ps ds => emptyClass c || ps.any vacant || ds.any (· != topData)
  | .differentIndividuals .. => true
  | .classAssertion _ c _ => fullClass c
  | .objectPropertyAssertion _ p _ _ => !vacant p
  | .negativeObjectPropertyAssertion _ p _ _ => vacant p
  | .dataPropertyAssertion _ p _ _ => p == topData
  | .negativeDataPropertyAssertion _ p _ _ => p != topData
  | .sameIndividual .. | .datatypeDefinition .. => false

def check (xs : List Axiom) : Bool := xs.all accepts

private theorem individual_id (a : Individual) : (interpretation v).individual a = a := by
  cases a <;> rfl

private theorem op_iff (p : ObjPropExpr) (x y : Individual) :
    (interpretation v).op p x y ↔ vacant p = false := by
  cases p <;> simp [Interpretation.op, vacant, interpretation]

private theorem no_edge {p : ObjPropExpr} (h : vacant p = true) (x y : Individual) :
    ¬ (interpretation v).op p x y := by simp [op_iff, h]

private theorem no_path {ps : List ObjPropExpr} (h : ps.any vacant = true) (x y : Individual) :
    ¬ (interpretation v).chain ps x y := by
  induction ps generalizing x with
  | nil => contradiction
  | cons p ps ih =>
    rintro ⟨z, edge, path⟩
    rcases Bool.or_eq_true_iff.mp h with hp | hs
    · exact no_edge v hp _ _ edge
    · exact ih hs z path

private theorem empty_part {c : ClassExpr} (h : emptyPart c = true) (x : Individual) :
    ¬ (interpretation v).expr c x := by
  cases c <;> simp only [emptyPart] at h <;> try contradiction
  · rw [Interpretation.expr]
    exact bne_iff_ne.mp h
  · rw [Interpretation.expr]
    rintro ⟨y, e, _⟩
    exact no_edge v h x y e
  · rw [Interpretation.expr]
    exact no_edge v h _ _
  · rw [Interpretation.expr]
    exact no_edge v h _ _
  · rw [Interpretation.expr]
    rintro ⟨d, rfl, y, edge, _⟩
    have ne : d ≠ topData := by simpa using h
    exact ne edge
  · rw [Interpretation.expr]
    exact bne_iff_ne.mp h

private theorem empty_class {c : ClassExpr} (h : emptyClass c = true) (x : Individual) :
    ¬ (interpretation v).expr c x := by
  unfold emptyClass at h
  split at h
  · obtain ⟨d, hd, ok⟩ := List.any_eq_true.mp h
    rw [Interpretation.expr]
    exact fun all => empty_part v ok x (all d hd)
  · rw [Interpretation.expr]
    rintro ⟨d, hd, mem⟩
    exact empty_part v (List.all_eq_true.mp h d hd) x mem
  · exact empty_part v h x

private theorem full_class {c : ClassExpr} (h : fullClass c = true) (x : Individual) :
    (interpretation v).expr c x := by
  cases c <;> simp only [fullClass] at h <;> try contradiction
  · rw [Interpretation.expr]
    exact beq_iff_eq.mp h
  · rw [Interpretation.expr]
    exact empty_class v h x
  · rw [Interpretation.expr]
    exact fun y e => False.elim (no_edge v h x y e)

private theorem characteristic_ok {ch : ObjPropChar} {p : ObjPropExpr}
    (h : characteristic ch p = true) : (interpretation v).characteristic ch p := by
  cases ch <;> simp_all [characteristic, Interpretation.characteristic, op_iff]

private theorem disjoint {cs : List ClassExpr} (h : cs.all emptyClass = true) :
    (interpretation v).disjoint cs := by
  intro a ha b hb diff x both
  exact empty_class v (List.all_eq_true.mp h a ha) x both.1

private theorem accepted (a : Axiom) (h : accepts a = true) :
    (interpretation v).holds a := by
  cases a <;> simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.false_eq_true, beq_iff_eq, bne_iff_ne] at h <;> rw [Interpretation.holds]
  case subClassOf =>
    intro x hx
    exact h.elim (fun ha => False.elim (empty_class v ha x hx)) (fun hb => full_class v hb x)
  case equivalentClasses =>
    intro a ha b hb x
    exact iff_of_false (empty_class v (List.all_eq_true.mp h a ha) x)
      (empty_class v (List.all_eq_true.mp h b hb) x)
  case disjointClasses => exact disjoint v h
  case disjointUnion =>
    refine ⟨fun x => iff_of_false h.1 ?_, disjoint v h.2⟩
    rintro ⟨a, ha, hx⟩
    exact empty_class v (List.all_eq_true.mp h.2 a ha) x hx
  case subObjectPropertyOf =>
    intro x y path
    exact h.elim (fun hs => False.elim (no_path v hs x y path)) ((op_iff v _ x y).mpr)
  case equivalentObjectProperties =>
    intro p hp q hq x y
    exact iff_of_false (no_edge v (List.all_eq_true.mp h p hp) x y)
      (no_edge v (List.all_eq_true.mp h q hq) x y)
  case disjointObjectProperties =>
    exact fun p hp _ _ _ x y both => no_edge v (List.all_eq_true.mp h p hp) x y both.1
  case inverseObjectProperties =>
    exact fun x y => iff_of_false (no_edge v h.1 x y) (no_edge v h.2 y x)
  case objectPropertyDomain | objectPropertyRange =>
    exact fun x y e => False.elim (no_edge v h x y e)
  case objectPropertyCharacteristic => exact characteristic_ok v h
  case subDataPropertyOf | dataPropertyDomain | dataPropertyRange =>
    exact fun _ _ e => False.elim (h e)
  case functionalDataProperty => exact fun _ _ _ e => False.elim (h e)
  case equivalentDataProperties =>
    intro p hp q hq _ _
    exact iff_of_false (bne_iff_ne.mp (List.all_eq_true.mp h p hp))
      (bne_iff_ne.mp (List.all_eq_true.mp h q hq))
  case disjointDataProperties =>
    exact fun p hp _ _ _ _ _ both => (bne_iff_ne.mp (List.all_eq_true.mp h p hp)) both.1
  case hasKey =>
    intro x y hx _ _ _ op dp
    rcases h with (hc | hp) | hd
    · exact False.elim (empty_class v hc x hx)
    · obtain ⟨p, mem, out⟩ := List.any_eq_true.mp hp
      obtain ⟨z, hz, _⟩ := op p mem
      exact False.elim (no_edge v out x z hz)
    · obtain ⟨p, mem, out⟩ := List.any_eq_true.mp hd
      obtain ⟨_, hz, _⟩ := dp p mem
      exact False.elim (bne_iff_ne.mp out hz)
  case differentIndividuals => simp only [individual_id]; exact fun _ _ _ _ ne => ne
  case classAssertion => exact full_class v h _
  case objectPropertyAssertion => exact (op_iff v _ _ _).mpr h
  case negativeObjectPropertyAssertion => exact no_edge v h _ _
  case dataPropertyAssertion | negativeDataPropertyAssertion => exact h
  all_goals trivial

/-- The checker depends only on which axioms occur. -/
theorem check_congr {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check, List.all_eq_true, same]

/-- A witness for the given vocabulary and datatype map, using exactly
the set of input axioms. No consistency decision follows on rejection. -/
theorem sound {xs : List Axiom} (h : check xs = true) :
    DS.Satisfiable v (fun a => a ∈ xs) :=
  ⟨_, _, interpretation v, (interpretation v).satisfies_model
    (fun a ha => accepted v a (List.all_eq_true.mp h a ha))⟩

#print axioms check_congr
#print axioms sound

section Controls
private def c : WfIri := ⟨"urn:class", rfl⟩
private def p : WfIri := ⟨"urn:property", rfl⟩
private def i := Individual.named ⟨"urn:person", rfl⟩

-- A named and an anonymous individual have distinct interpretations here.
-- A property chain with any empty link has no paths.
#guard check [.disjointClasses [] [.cls c, .cls nothing],
  .differentIndividuals [] [i, .anon "urn:person"],
  .negativeObjectPropertyAssertion [] (.inverse p) i i,
  .subObjectPropertyOf [] (.chain [.prop topObject, .inverse p]) (.prop bottomObject),
  .hasKey [] (.cls thing) [.prop p] []]
#guard !check [.subObjectPropertyOf [] (.chain [.prop topObject, .inverse topObject])
  (.prop bottomObject)]
#guard !check [.negativeObjectPropertyAssertion [] (.inverse topObject) i i]
#guard !check [.subClassOf [] (.cls thing) (.cls nothing)]
-- An ordinary named class could have members in another model.
#guard !check [.classAssertion [] (.cls c) i]
private def someData := ClassExpr.dataSomeValuesFrom [p] (.datatype rdfsLiteral)
#guard check [.equivalentClasses [] [.cls c, .intersection [.cls thing, someData]]]
#guard check [.equivalentClasses [] [.cls c, .intersection [.cls c,
  .dataSomeValuesFrom [topData] (.datatype rdfsLiteral)]]]
#guard !check [.equivalentClasses [] [.cls c, .intersection [.cls thing,
  .dataSomeValuesFrom [topData] (.datatype rdfsLiteral)]]]
#guard check [.equivalentClasses [] [.cls c, .union [.cls nothing, someData]]]
#guard !check [.equivalentClasses [] [.cls c, .union [.cls thing, someData]]]
end Controls

end L4Factoidal.OWL.EmptyWitness
