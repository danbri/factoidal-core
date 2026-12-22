/-
OWL 2 Direct Semantics (2012), §1 and §§2.3–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

For the truth conditions in a *fixed* vocabulary one may drop declarations
and annotations. They still matter for structural identity, parsing, DL and
profiles. Compare the axiom sets of already resolved imports closures.
A successful comparison does not supply a common vocabulary or datatype map.
-/
import L4Factoidal.OWL.DirectOntologyLaws

namespace L4Factoidal.OWL.DS
open Struct Struct.Structural

/-- The logical part of an axiom in the second edition. Anonymous
individuals retain their identifiers and property chains retain order. -/
def logicalPart : Axiom → Option Axiom
  | .declaration .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => none
  | .subClassOf _ a b => some (.subClassOf [] a b)
  | .equivalentClasses _ cs => some (.equivalentClasses [] cs)
  | .disjointClasses _ cs => some (.disjointClasses [] cs)
  | .disjointUnion _ i cs => some (.disjointUnion [] i cs)
  | .subObjectPropertyOf _ a b => some (.subObjectPropertyOf [] a b)
  | .equivalentObjectProperties _ ps => some (.equivalentObjectProperties [] ps)
  | .disjointObjectProperties _ ps => some (.disjointObjectProperties [] ps)
  | .inverseObjectProperties _ p q => some (.inverseObjectProperties [] p q)
  | .objectPropertyDomain _ p c => some (.objectPropertyDomain [] p c)
  | .objectPropertyRange _ p c => some (.objectPropertyRange [] p c)
  | .objectPropertyCharacteristic _ k p => some (.objectPropertyCharacteristic [] k p)
  | .subDataPropertyOf _ p q => some (.subDataPropertyOf [] p q)
  | .equivalentDataProperties _ ps => some (.equivalentDataProperties [] ps)
  | .disjointDataProperties _ ps => some (.disjointDataProperties [] ps)
  | .dataPropertyDomain _ d c => some (.dataPropertyDomain [] d c)
  | .dataPropertyRange _ d r => some (.dataPropertyRange [] d r)
  | .functionalDataProperty _ d => some (.functionalDataProperty [] d)
  | .datatypeDefinition _ d r => some (.datatypeDefinition [] d r)
  | .hasKey _ c ps ds => some (.hasKey [] c ps ds)
  | .sameIndividual _ xs => some (.sameIndividual [] xs)
  | .differentIndividuals _ xs => some (.differentIndividuals [] xs)
  | .classAssertion _ c a => some (.classAssertion [] c a)
  | .objectPropertyAssertion _ p x y => some (.objectPropertyAssertion [] p x y)
  | .negativeObjectPropertyAssertion _ p x y => some (.negativeObjectPropertyAssertion [] p x y)
  | .dataPropertyAssertion _ d x l => some (.dataPropertyAssertion [] d x l)
  | .negativeDataPropertyAssertion _ d x l => some (.negativeDataPropertyAssertion [] d x l)

def logicalAxioms (P : DS.Ontology) : DS.Ontology :=
  fun a => ∃ b, P b ∧ logicalPart b = some a

/-- Equality here is a sufficient condition for preserving meaning.
It is stronger than logical equivalence and weaker than requiring the
same structural axioms. -/
def logicalIds (P : DS.Ontology) : AxiomId → Prop :=
  image axiomId (logicalAxioms P)

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
  {P Q P' Q' : DS.Ontology}

set_option maxHeartbeats 2100000 in
/-- Erasure respects §2.1 structural identity, including unordered
associations within an axiom. -/
theorem logicalPart_congr {a b : Axiom} (h : axiomId a = axiomId b) :
    (logicalPart a).map axiomId = (logicalPart b).map axiomId := by
  cases a <;> cases b <;> simp [axiomId] at h
  all_goals simp [logicalPart, axiomId] <;> exact h.2

private theorem mem_logicalIds (O : DS.Ontology) (i : AxiomId) :
    logicalIds O i ↔ ∃ a, O a ∧ (logicalPart a).map axiomId = some i := by
  constructor
  · rintro ⟨b, ⟨a, ha, e⟩, rfl⟩
    exact ⟨a, ha, by rw [e]; rfl⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hb, eq⟩ := Option.map_eq_some_iff.mp h
    exact ⟨b, ⟨a, ha, hb⟩, eq⟩

theorem logicalIds_congr (h : image axiomId P = image axiomId Q) :
    logicalIds P = logicalIds Q := by
  funext i
  apply propext
  rw [mem_logicalIds, mem_logicalIds]
  obtain ⟨left,right⟩ := (image_eq_iff ..).mp h
  constructor
  · rintro ⟨a, ha, e⟩
    obtain ⟨b, hb, same⟩ := left a ha
    exact ⟨b, hb, (logicalPart_congr same).symm.trans e⟩
  · rintro ⟨b, hb, e⟩
    obtain ⟨a, ha, same⟩ := right b hb
    exact ⟨a, ha, (logicalPart_congr same).trans e⟩

namespace Interpretation
variable (I : Interpretation v Obj Data)

theorem holds_logicalPart (a : Axiom) :
    I.holds a ↔ ∀ b, logicalPart a = some b → I.holds b := by
  cases a <;> simp only [logicalPart, reduceCtorEq, Option.some.injEq, forall_eq',
    false_implies]
  all_goals first | rfl | exact ⟨fun _ _ => True.intro, fun _ => True.intro⟩

/-- All statements use the same assignment before the existential
quantification of §2.4. -/
theorem satisfies_logical (O : DS.Ontology) :
    I.Satisfies (logicalAxioms O) ↔ I.Satisfies O := by
  constructor
  · exact fun h a ha => (I.holds_logicalPart a).mpr fun b hb => h b ⟨a,ha,hb⟩
  · rintro h b ⟨a,ha,hb⟩
    exact (I.holds_logicalPart a).mp (h a ha) b hb

theorem model_logicalIds (O : DS.Ontology) :
    I.modelIds (logicalIds O) ↔ I.Model O := by
  rw [logicalIds, I.modelIds_image]
  exact exists_congr fun σ => (I.reassign σ).satisfies_logical O

theorem model_of_logicalIds (h : logicalIds P = logicalIds Q) :
    I.Model P ↔ I.Model Q := by
  rw [← I.model_logicalIds P, ← I.model_logicalIds Q, h]
end Interpretation

theorem equivalent_of_logicalIds (v : Vocabulary D) (h : logicalIds P = logicalIds Q) :
    Equivalent v P Q :=
  ⟨fun _ _ I => (I.model_of_logicalIds h).mp, fun _ _ I => (I.model_of_logicalIds h).mpr⟩

theorem entails_of_logicalIds (v : Vocabulary D)
    (hp : logicalIds P = logicalIds P') (hq : logicalIds Q = logicalIds Q') :
    Entails v P Q ↔ Entails v P' Q' := by
  have p := equivalent_of_logicalIds v hp
  have q := equivalent_of_logicalIds v hq
  exact ⟨fun h => entails_trans v p.2 (entails_trans v h q.1),
    fun h => entails_trans v p.1 (entails_trans v h q.2)⟩

namespace Context
variable {standard : DatatypeMap V} (C : Context standard) {A A' B B' : C.Theory}

theorem consistent_congr (h : logicalIds A.val = logicalIds A'.val) :
    C.Consistent A ↔ C.Consistent A' :=
  equivalent_equisatisfiable C.vocab (equivalent_of_logicalIds C.vocab h)

theorem consequence_congr (ha : logicalIds A.val = logicalIds A'.val)
    (hb : logicalIds B.val = logicalIds B'.val) :
    C.Consequence A B ↔ C.Consequence A' B' :=
  entails_of_logicalIds C.vocab ha hb
end Context

#print axioms logicalIds_congr
#print axioms Interpretation.holds_logicalPart
#print axioms Interpretation.model_logicalIds
#print axioms equivalent_of_logicalIds
#print axioms Context.consistent_congr
#print axioms Context.consequence_congr
end L4Factoidal.OWL.DS
