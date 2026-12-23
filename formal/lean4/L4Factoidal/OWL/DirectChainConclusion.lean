/-
OWL 2 Structural Specification §§3.6, 5.8.1 and 9.2.1, Direct
Semantics §§2.3–2.5 and Conformance §3.1.2.1, second edition.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

An assertion can follow from a chain without being a complete DL
document. Declarations used to disambiguate the syntax do not
automatically enter the axiom closure of the document being read.
-/
import L4Factoidal.OWL.DirectChainAssertion
import L4Factoidal.OWL.MappingFirstTasks
import L4Factoidal.OWL.DirectTestInputs

namespace L4Factoidal.OWL.DS.ChainConclusion
open L4Factoidal.RDF Struct Struct.Structural Mapping Conformance Profiles.Identification

/-- The theory of a single named assertion. -/
def goal (p x z : WfIri) : DS.Ontology :=
  fun a => a = .objectPropertyAssertion [] (.prop p) (.named x) (.named z)

/-- A separate theory with the property declaration included. -/
def declared (p x z : WfIri) : DS.Ontology :=
  fun a => goal p x z a ∨ a = .declaration [] .objectProperty p

variable {V : Type} {D : DatatypeMap V} {v : Vocabulary D}
    {p x z : WfIri} {O : DS.Ontology} {sub : SubObjProp} {tags : List Annotation}

/-- Projection.
Says: Dropping the declaration preserves the logical axiom set.
Does not say: This operation preserves structural typing. -/
theorem same_logical (p x z : WfIri) :
    logicalIds (goal p x z) = logicalIds (declared p x z) := by
  unfold logicalIds
  congr 1
  funext a
  apply propext
  constructor
  · rintro ⟨f,edge,eq⟩
    exact ⟨f,.inl edge,eq⟩
  · rintro ⟨f,edge | rfl,eq⟩
    · exact ⟨f,edge,eq⟩
    · contradiction

/-- Consequence.
Says: An asserted path through the chain entails either conclusion
in the same vocabulary. Repetitions in the chain retain their order.
Does not say: The premise has a model or the conclusion has a DL reading. -/
theorem entails (v : Vocabulary D)
    (rule : O (.subObjectPropertyOf tags sub (.prop p)))
    (path : AssertedPath O (subOperands sub) (.named x) (.named z)) :
    Entails v O (goal p x z) ∧ Entails v O (declared p x z) := by
  have bare : Entails v O (goal p x z) := by
    apply (entails_iff_satisfaction v ..).mpr
    intro U W I sat
    apply I.satisfies_model
    rintro a (eq : a = .objectPropertyAssertion [] (.prop p) (.named x) (.named z))
    subst a
    exact I.chain_assertion sat rule path []
  exact ⟨bare,(entails_of_logicalIds v rfl (same_logical p x z)).mp bare⟩

/-- Conformance.
Says: A premise model and the path suffice for the positive test's
semantic conditions on any logically equivalent selected target.
Does not say: Equivalent targets are transcriptions of one document. -/
theorem positive {input : Purpose → DS.Ontology}
    (sat : Satisfiable v (input .premise))
    (rule : input .premise (.subObjectPropertyOf tags sub (.prop p)))
    (path : AssertedPath (input .premise) (subOperands sub) (.named x) (.named z))
    (target : Equivalent v (goal p x z) (input .conclusion)) :
    Conformance.Task.ValidReading v .positive input :=
  (Conformance.Task.positive_iff v input).mpr
    ⟨sat,entails_trans v (entails v rule path).1 target.1⟩

/-- Necessity.
Says: Every occurrence of the assertion in a typed closure requires
an object property declaration there or a Table 5 built-in.
Does not say: The declaration must be in the root document. -/
theorem required (typed : DL.Typing (image axiomId O))
    (edge : O (.objectPropertyAssertion tags (.prop p) (.named x) (.named z))) :
    DL.Declared (image axiomId O) .objectProperty p :=
  typed.1 _ _ (by decide) ⟨_,⟨_,edge,rfl⟩,.inl rfl⟩

/-- Exclusion.
Says: For a non-built-in property the isolated assertion is insufficient
for §5.8.1, regardless of the declarations available to a reader.
Does not say: The property name cannot be declared by an import. -/
theorem untyped (ordinary : ¬ DL.Builtin .objectProperty p) (x z : WfIri) :
    ¬ DL.Typing (image axiomId (goal p x z)) := by
  intro typed
  rcases required (O := goal p x z) (p := p) (x := x) (z := z) (tags := []) typed rfl with
    built | ⟨_,a,edge,eq⟩
  · exact ordinary built
  · unfold goal at edge
    subst a
    contradiction

/-- Input condition.
Says: The actual axiom closure of every admissible reading must meet
the mandatory typing conditions independently of the mapping route.
Does not say: A declaration on the other side of a query is available. -/
theorem typed_input {Id : Type} {d : RdfInput Id} {r : FirstReading}
    (ok : r.DLInput d v O) : DL.Typing (image axiomId O) := by
  obtain ⟨_,_,_,_,_,_,_,_,valid,rfl⟩ := ok
  exact valid.atRoot.closure.typing

/-- Separation.
Says: Even a successful disambiguation producing only this axiom
cannot give a DL input for a non-built-in property.
Does not say: The logically equivalent declared theory fails typing. -/
theorem no_input {Id : Type} (d : RdfInput Id) (r : FirstReading) (v : Vocabulary D)
    (ordinary : ¬ DL.Builtin .objectProperty p) (x z : WfIri) :
    ¬ r.DLInput d v (goal p x z) :=
  fun ok => untyped ordinary x z (typed_input ok)

/-- Characterisation.
Says: In the declared theory only the one written property is added
to the implicit declarations from Table 5.
Does not say: It would be legal to redeclare a reserved name. -/
theorem declarations_iff (p x z i : WfIri) (k : EntityKind) :
    DL.Declared (image axiomId (declared p x z)) k i ↔
      DL.Builtin k i ∨ (k = .objectProperty ∧ i = p) := by
  constructor
  · rintro (b | ⟨_,a,(edge | rfl),eq⟩)
    · exact .inl b
    · unfold goal at edge
      subst a
      contradiction
    · simp [axiomId] at eq
      exact .inr ⟨eq.2.1.symm,eq.2.2.symm⟩
  · rintro (b | ⟨rfl,rfl⟩)
    · exact .inl b
    · exact .inr ⟨_,_,.inr rfl,rfl⟩

/-- Characterisation.
Says: The declared theory satisfies mandatory typing exactly when
no implicit declaration gives the predicate a different property kind.
Does not say: Every entity of the theory has been explicitly declared. -/
theorem typing_iff (p x z : WfIri) :
    DL.Typing (image axiomId (declared p x z)) ↔
      ∀ k, DL.PropertyKind k → DL.Builtin k p → k = .objectProperty := by
  simp only [DL.Typing,declarations_iff]
  constructor
  · intro typed k prop builtin
    exact typed.2.1 k .objectProperty p prop trivial (.inl builtin) (.inr ⟨rfl,rfl⟩)
  · intro compatible
    refine ⟨?_,?_,?_⟩
    · rintro k i req ⟨_,⟨a,(edge | rfl),rfl⟩,occurs⟩
      · unfold goal at edge
        subst a
        cases k <;>
          simp [axiomId,DL.Entity.inAxiom,DL.Entity.inBody,DL.Entity.annotationUse,
            DL.Entity.annotationBody,DL.Uses,DL.Datatype.inAxiom,DL.Datatype.inBody,
            DL.Datatype.annotations,images,image,members] at req occurs
        exact .inr ⟨rfl,occurs⟩
      · cases k <;>
          simp [axiomId,DL.Entity.inAxiom,DL.Entity.inBody,DL.Entity.annotationUse,
            DL.Entity.annotationBody,DL.Uses,DL.Datatype.inAxiom,DL.Datatype.inBody,
            DL.Datatype.annotations,images,image,members] at req occurs
        exact .inr ⟨rfl,occurs⟩
    · rintro k l i hk hl (a | ⟨rfl,rfl⟩) (b | ⟨rfl,eq⟩)
      · exact a.disjoint b
      · exact compatible _ hk (eq ▸ a)
      · exact (compatible _ hl b).symm
      · rfl
    · rintro i (a | ⟨h,_⟩) (b | ⟨e,_⟩)
      · cases a.disjoint b
      all_goals contradiction

/-- Separation.
Says: The named subject alone prevents this two-axiom theory from
meeting the optional §5.8.2 declaration check.
Does not say: A named individual must be declared under §5.8.1. -/
theorem missing_individual (p x z : WfIri) :
    ¬ DL.ConsistentDeclarations (image axiomId (declared p x z)) := by
  intro all
  have named := all .namedIndividual x
    ⟨_,⟨.objectPropertyAssertion [] (.prop p) (.named x) (.named z),.inl rfl,rfl⟩,
      rfl, .inl rfl⟩
  simp [declarations_iff,DL.Builtin] at named

#print axioms declarations_iff
#print axioms typing_iff
#print axioms missing_individual
#print axioms same_logical
#print axioms entails
#print axioms positive
#print axioms required
#print axioms untyped
#print axioms typed_input
#print axioms no_input
end L4Factoidal.OWL.DS.ChainConclusion
