/-
Profile controls at the source boundary. These exercise only the
annotation restrictions. Declarations, lexical mappings and the
remaining DL grammar are tested separately.
-/
import L4Factoidal.OWL.ProfileAnnotations

namespace L4Factoidal.OWL.Profiles.AnnotationTests
open L4Factoidal.RDF Struct AnnotationRules

private def property : WfIri := ⟨"urn:note", rfl⟩
private def target : WfIri := ⟨"urn:target", rfl⟩
private def flag : WfLiteral := ⟨⟨"true", xsdBoolean, none, none⟩, rfl⟩
private def ratio : WfLiteral := ⟨⟨"1/3", ⟨nsOwl ++ "rational", rfl⟩, none, none⟩, rfl⟩
private def tagged : WfLiteral := ⟨⟨"chat", rdfLangString, some "fr", none⟩, rfl⟩
private def directed : WfLiteral := ⟨⟨"chat", rdfDirLangString, some "fr", some .ltr⟩, rfl⟩

private def ontology (ann : Annotation) : DL.Source :=
  ⟨none, none, fun _ => False, fun a => a = ann, fun _ => False⟩

private def singleton (ax : Axiom) : DL.Source :=
  ⟨none, none, fun _ => False, fun _ => False, fun a => a = ax⟩

private def assertion (s : Individual) (v : AnnValue) : DL.Source :=
  singleton (.annotationAssertion [] property s v)

private def nested (v : AnnValue) : Annotation :=
  .mk [.mk [.mk [] property v] property (.iri target)] property (.iri target)

private theorem ontology_iff (subject : Individual → Prop) (value : Structural.ValueId → Prop)
    (ann : Annotation) :
    onSource subject value (ontology ann) ↔ tree value (Structural.annotationId ann) := by
  rw [source_iff]
  simp [ontology]

private theorem declaration_iff (subject : Individual → Prop) (value : Structural.ValueId → Prop)
    (ann : Annotation) :
    onSource subject value (singleton (.declaration [ann] .cls target)) ↔
      tree value (Structural.annotationId ann) := by
  rw [source_iff]
  simp [singleton, onAxiom, Structural.axiomId, DL.Datatype.annotations, Structural.images,
    Structural.image, Structural.members]

private theorem assertion_iff' (subject : Individual → Prop) (value : Structural.ValueId → Prop)
    (s : Individual) (v : AnnValue) :
    onSource subject value (assertion s v) ↔ subject s ∧ value (Structural.valueId v) := by
  rw [source_iff]
  simp [assertion, singleton, assertion_iff]

private theorem nested_iff (value : Structural.ValueId → Prop) (v : AnnValue) :
    tree value (Structural.annotationId (nested v)) ↔
      value (.iri target) ∧ value (Structural.valueId v) := by
  simp [nested, tree_iff, Structural.valueId]

/-- The prohibited Boolean literal is two annotation levels below
the ontology. No logical axiom mentions its datatype. -/
theorem ontology_boolean :
    let x := ontology (nested (.lit flag))
    ¬ EL.Annotations x ∧ ¬ QL.Annotations x ∧ RL.Annotations x := by
  simp only [EL.Annotations, QL.Annotations, RL.Annotations, Annotations, NamedAnnotations,
    ontology_iff, nested_iff, literal_iff]
  simp [allowedValue, noAnonymous, Structural.valueId, LiteralAllowed, flag]
  decide

/-- An annotation on a declaration can likewise contain a nested
literal. The direction of the profile distinction reverses here. -/
theorem axiom_rational :
    let x := singleton (.declaration [nested (.lit ratio)] .cls target)
    EL.Annotations x ∧ QL.Annotations x ∧ ¬ RL.Annotations x := by
  simp only [EL.Annotations, QL.Annotations, RL.Annotations, Annotations, NamedAnnotations,
    declaration_iff, nested_iff, literal_iff]
  simp [allowedValue, noAnonymous, Structural.valueId, LiteralAllowed, ratio]
  decide

theorem assertion_boolean :
    let x := assertion (.named target) (.lit flag)
    ¬ EL.Annotations x ∧ RL.Annotations x := by
  simp only [EL.Annotations, RL.Annotations, Annotations, NamedAnnotations,
    assertion_iff', literal_iff]
  simp [Named, noAnonymous, Structural.valueId, LiteralAllowed, flag]
  decide

-- An IRI that happens to name a datatype is still just an IRI here.
theorem bare_iri : EL.Annotations (assertion (.named xsdBoolean) (.iri xsdBoolean)) := by
  simp [EL.Annotations, Annotations, NamedAnnotations, assertion_iff', Structural.valueId,
    Named, allowedValue, noAnonymous]

theorem anonymous_subject :
    let x := assertion (.anon "node") (.iri target)
    ¬ EL.Annotations x ∧ ¬ QL.Annotations x ∧ RL.Annotations x := by
  simp [EL.Annotations, QL.Annotations, RL.Annotations, Annotations, NamedAnnotations,
    assertion_iff', Structural.valueId, Named, allowedValue, noAnonymous]

theorem anonymous_value :
    let x := assertion (.named target) (.anon "node")
    ¬ EL.Annotations x ∧ ¬ QL.Annotations x ∧ RL.Annotations x := by
  simp [EL.Annotations, QL.Annotations, RL.Annotations, Annotations, NamedAnnotations,
    assertion_iff', Structural.valueId, allowedValue, noAnonymous]

theorem nested_anonymous :
    let x := ontology (nested (.anon "node"))
    ¬ EL.Annotations x ∧ ¬ QL.Annotations x ∧ RL.Annotations x := by
  simp [EL.Annotations, QL.Annotations, RL.Annotations, Annotations, NamedAnnotations,
    ontology_iff, nested_iff, Structural.valueId, allowedValue, noAnonymous]

theorem language_tag :
    let x := assertion (.named target) (.lit tagged)
    EL.Annotations x ∧ QL.Annotations x ∧ RL.Annotations x := by
  simp only [EL.Annotations, QL.Annotations, RL.Annotations, Annotations, NamedAnnotations,
    assertion_iff', literal_iff]
  simp [Named, noAnonymous, Structural.valueId, LiteralAllowed, tagged]
  decide

theorem no_direction (allowed : String → Prop) :
    ¬ Annotations allowed (assertion (.named target) (.lit directed)) := by
  rw [Annotations, assertion_iff', literal_iff]
  exact fun h => nomatch h.2.no_direction

#print axioms ontology_boolean
#print axioms axiom_rational
#print axioms assertion_boolean
#print axioms anonymous_subject
#print axioms anonymous_value
#print axioms nested_anonymous
#print axioms language_tag
#print axioms no_direction

end L4Factoidal.OWL.Profiles.AnnotationTests
