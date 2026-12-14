/-
OWL 2 Direct Semantics, §§2.3–2.5, especially Table 9.
https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/#Changes_Since_Recommendation

The 2009 text tests ISNAMED relative to the whole axiom closure of
each ontology. In 2012 NAMED belongs to the interpretation and stays
fixed across an entailment question. This module isolates the change.
Use the same disambiguated structural terms, datatype map and shared
truth conditions in the comparison. This does not assert equivalence
of the two editions' syntax or datatype requirements.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.DS.FirstEdition
open L4Factoidal.RDF Struct

/-- Occurrence in a named-individual position. A punned class, property
or datatype IRI on its own is not a named-individual occurrence. -/
def inClass (i : WfIri) : ClassExpr → Prop
  | .intersection cs | .union cs => ∃ c, ∃ _ : c ∈ cs, inClass i c
  | .complement c | .someValuesFrom _ c | .allValuesFrom _ c => inClass i c
  | .oneOf xs => Individual.named i ∈ xs
  | .hasValue _ x => x = .named i
  | .minCard _ _ c | .maxCard _ _ c | .exactCard _ _ c =>
    ∃ d, ∃ _ : d ∈ c, inClass i d
  | .cls .. | .hasSelf .. | .dataSomeValuesFrom .. | .dataAllValuesFrom ..
  | .dataHasValue .. | .dataMinCard .. | .dataMaxCard .. | .dataExactCard .. => False

/-- The occurrence test counts explicit declarations of named individuals
in the axiom closure. Annotation subjects and values are IRIs or anonymous
individuals, so a bare IRI in an annotation cannot add a name. -/
def mentions (i : WfIri) : Axiom → Prop
  | .declaration _ k j => k = .namedIndividual ∧ j = i
  | .subClassOf _ c d => inClass i c ∨ inClass i d
  | .equivalentClasses _ cs | .disjointClasses _ cs | .disjointUnion _ _ cs =>
    ∃ c ∈ cs, inClass i c
  | .objectPropertyDomain _ _ c | .objectPropertyRange _ _ c
  | .dataPropertyDomain _ _ c | .hasKey _ c _ _ => inClass i c
  | .sameIndividual _ xs | .differentIndividuals _ xs => Individual.named i ∈ xs
  | .classAssertion _ c x => inClass i c ∨ x = .named i
  | .objectPropertyAssertion _ _ x y | .negativeObjectPropertyAssertion _ _ x y =>
    x = .named i ∨ y = .named i
  | .dataPropertyAssertion _ _ x _ | .negativeDataPropertyAssertion _ _ x _ => x = .named i
  | .subObjectPropertyOf .. | .equivalentObjectProperties .. | .disjointObjectProperties ..
  | .inverseObjectProperties .. | .objectPropertyCharacteristic .. | .subDataPropertyOf ..
  | .equivalentDataProperties .. | .disjointDataProperties .. | .dataPropertyRange ..
  | .functionalDataProperty .. | .datatypeDefinition .. | .annotationAssertion ..
  | .subAnnotationPropertyOf .. | .annotationPropertyDomain .. | .annotationPropertyRange .. =>
    False

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
variable (I : Interpretation v Obj Data)

/-- 2009 §2.3. The argument O is the standardised-apart axiom closure.
The extra NAMED field of our common carrier is unused by this edition.
Every nine-component interpretation can be extended by the whole object
domain for that field. -/
def isNamed (O : Ontology) (x : Obj) : Prop :=
  ∃ i, I.named i = x ∧ ∃ a, O a ∧ mentions i a

def holds (O : Ontology) : Axiom → Prop
  | .hasKey _ c ps ds =>
    ∀ x y, I.expr c x → isNamed I O x → I.expr c y → isNamed I O y →
      (∀ p ∈ ps, ∃ z, I.op p x z ∧ I.op p y z ∧ isNamed I O z) →
      (∀ d ∈ ds, ∃ w, I.dp d x w ∧ I.dp d y w) → x = y
  | a => I.holds a

def Satisfies (O : Ontology) : Prop := ∀ a, O a → holds I O a

def Model (O : Ontology) : Prop := ∃ σ, Satisfies (I.reassign σ) O

def Satisfiable (v : Vocabulary D) (O : Ontology) : Prop :=
  ∃ (o d : Type) (J : Interpretation v o d), Model J O

/-- Compute the two occurrence tests independently. Names in the
conclusion need not occur in the premise. -/
def Entails (v : Vocabulary D) (P Q : Ontology) : Prop :=
  ∀ (o d : Type) (J : Interpretation v o d), Model J P → Model J Q

def KeyFree (O : Ontology) : Prop := ∀ anns c ps ds, ¬ O (.hasKey anns c ps ds)

theorem keyFree_model {O : Ontology} (h : KeyFree O) : Model I O ↔ I.Model O := by
  apply exists_congr
  intro σ
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  cases a with
  | hasKey => exact False.elim (h _ _ _ _ ha)
  | _ => rfl

theorem keyFree_entails {P Q : Ontology} (hp : KeyFree P) (hq : KeyFree Q) :
    Entails v P Q ↔ DS.Entails v P Q := by
  unfold Entails DS.Entails
  simp only [keyFree_model _ hp, keyFree_model _ hq]

/-- With names drawn from the vocabulary, every witness of ISNAMED
belongs to NAMED. A 2012 key therefore implies its 2009 condition in
the same interpretation. The reverse implication can fail. -/
theorem model_of_second {O : Ontology}
    (names : ∀ a, O a → ∀ i, mentions i a → v.individuals (.named i))
    (h : I.Model O) : Model I O := by
  obtain ⟨σ, hσ⟩ := h
  have named : ∀ x, isNamed (I.reassign σ) O x → I.isNamed x := by
    rintro _ ⟨i, rfl, a, ha, hi⟩
    exact I.named_mem i (names a ha i hi)
  refine ⟨σ, ?_⟩
  intro a ha
  have valid := hσ a ha
  cases a with
  | hasKey =>
    intro x y cx nx cy ny common data
    refine valid x y cx (named x nx) cy (named y ny) ?_ data
    intro p hp
    obtain ⟨z, zx, zy, nz⟩ := common p hp
    exact ⟨z, zx, zy, named z nz⟩
  | _ => exact valid

#print axioms keyFree_model
#print axioms keyFree_entails
#print axioms model_of_second
end L4Factoidal.OWL.DS.FirstEdition
