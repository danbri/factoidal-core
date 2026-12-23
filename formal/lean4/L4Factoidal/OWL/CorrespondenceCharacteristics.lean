/-
OWL 2 Direct Semantics (2012), §2.3.2, Table 6.
OWL 2 RDF-Based Semantics (2012), §5.13, Table 5.13.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The Direct characteristic quantifies over objects. Its RDF counterpart
quantifies over resources and also requires property typing. A pair
or triple is outside the image as soon as one coordinate is outside.
-/
import L4Factoidal.OWL.CorrespondenceClasses
import L4Factoidal.OWL.MappingBinaryAxioms

namespace L4Factoidal.OWL.Correspondence
open L4Factoidal.RDF Struct RdfBased Mapping.Axioms

section
variable {α β : Type} (e : α → β)

def OutsidePair (P : β → β → Prop) : Prop :=
  Outside (fun a : α × α => (e a.1,e a.2)) (fun z => P z.1 z.2)

def OutsideTriple (P : β → β → β → Prop) : Prop :=
  Outside (fun a : α × α × α => (e a.1,e a.2.1,e a.2.2)) (fun z => P z.1 z.2.1 z.2.2)

private theorem pairs (P : β → β → Prop) :
    (∀ x y, P x y) ↔ (∀ x y, P (e x) (e y)) ∧ OutsidePair e P := by
  simpa only [Prod.forall,OutsidePair] using
    forall_iff (fun a : α × α => (e a.1,e a.2)) (fun z => P z.1 z.2)

private theorem triples (P : β → β → β → Prop) :
    (∀ x y z, P x y z) ↔ (∀ x y z, P (e x) (e y) (e z)) ∧ OutsideTriple e P := by
  simpa only [Prod.forall,OutsideTriple] using
    forall_iff (fun a : α × α × α => (e a.1,e a.2.1,e a.2.2)) (fun z => P z.1 z.2.1 z.2.2)

/-- The outstanding resource tuples in the corresponding row of Table 5.13. -/
def OutsideCharacteristic (R : β → β → Prop) : ObjPropChar → Prop
  | .functional => OutsideTriple e (fun x y z => R x y → R x z → y = z)
  | .inverseFunctional => OutsideTriple e (fun x y z => R x z → R y z → x = y)
  | .reflexive => Outside e (fun x => R x x)
  | .irreflexive => Outside e (fun x => ¬ R x x)
  | .symmetric => OutsidePair e (fun x y => R x y → R y x)
  | .asymmetric => OutsidePair e (fun x y => R x y → ¬ R y x)
  | .transitive => OutsideTriple e (fun x y z => R x y → R y z → R x z)

private theorem outside_of_onto (onto : ∀ z, ∃ x, e x = z) (R : β → β → Prop)
    (ch : ObjPropChar) : OutsideCharacteristic e R ch := by
  have one (P : β → Prop) : Outside e P := fun x out => (out (onto x)).elim
  have two (P : β → β → Prop) : OutsidePair e P := by
    rintro ⟨x,y⟩ out
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    exact (out ⟨(a,b),rfl⟩).elim
  have three (P : β → β → β → Prop) : OutsideTriple e P := by
    rintro ⟨x,y,z⟩ out
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    obtain ⟨c,rfl⟩ := onto z
    exact (out ⟨(a,b,c),rfl⟩).elim
  cases ch <;> simp only [OutsideCharacteristic] <;> first | exact one _ | exact two _ | exact three _
end

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {i : RDF.Interp} {e : Obj → i.idom}
    {params : Parameters i} {r : ObjPropExpr} {p : i.idom}
    (agree : ∀ x y, I.op r x y ↔ i.iext p (e x) (e y))
    (inj : ∀ x y, e x = e y → x = y) (h : SemanticTables i params)
    (ch : ObjPropChar) (ann : List Annotation)
include agree inj h

/-- Exact comparison.
Says: each RDF characteristic requires precisely property typing, the
Direct axiom and the tests on tuples with at least one outside coordinate.
Does not say: checking tuples entirely outside the image suffices. -/
theorem characteristic_iff :
    icext i p (i.iIri (characteristicType ch)) ↔
      icext i p (i.iIri RDFS.rdfProperty) ∧
      I.holds (.objectPropertyCharacteristic ann ch r) ∧
      OutsideCharacteristic e (i.iext p) ch := by
  have eq (x y : Obj) : e x = e y ↔ x = y := ⟨inj x y,congrArg e⟩
  cases ch
  case' functional => refine (h.properties.functional p).trans ?_
  case' inverseFunctional => refine (h.properties.inverseFunctional p).trans ?_
  case' reflexive => refine (h.properties.reflexive p).trans ?_
  case' irreflexive => refine (h.properties.irreflexive p).trans ?_
  case' symmetric => refine (h.properties.symmetric p).trans ?_
  case' asymmetric => refine (h.properties.asymmetric p).trans ?_
  case' transitive => refine (h.properties.transitive p).trans ?_
  all_goals
    first | rw [triples e] | rw [pairs e] | rw [forall_iff e]
    simp only [DS.Interpretation.holds,DS.Interpretation.characteristic,
      OutsideCharacteristic,← agree,eq]

/-- Restriction to embedded objects.
Says: RDF membership in any of the seven characteristic classes implies
the corresponding Direct condition under injective pairwise agreement.
Does not say: every RDF successor of an embedded object lies in the image. -/
theorem characteristic_of_rdf (mem : icext i p (i.iIri (characteristicType ch))) :
    I.holds (.objectPropertyCharacteristic ann ch r) :=
  ((characteristic_iff agree inj h ch ann).mp mem).2.1

/-- Full coverage.
Says: when every RDF resource is represented, property typing and the
Direct axiom together characterise RDF membership.
Does not say: the map must be onto for any particular characteristic to hold. -/
theorem characteristic_iff_onto (onto : ∀ z, ∃ x, e x = z) :
    icext i p (i.iIri (characteristicType ch)) ↔
      icext i p (i.iIri RDFS.rdfProperty) ∧ I.holds (.objectPropertyCharacteristic ann ch r) := by
  rw [characteristic_iff agree inj h ch ann,and_iff_left (outside_of_onto e onto _ _)]

#print axioms characteristic_iff
#print axioms characteristic_of_rdf
#print axioms characteristic_iff_onto
end L4Factoidal.OWL.Correspondence
