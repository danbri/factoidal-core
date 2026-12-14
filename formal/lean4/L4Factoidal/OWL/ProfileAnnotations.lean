/-
OWL 2 Profiles, second edition, §§2.2.1, 3.2.1, 4.2.1 and 6.1–6.3.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/
OWL 2 Structural Specification §§5.7, 10, 13.1 and 13.2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

Each profile imports the general definitions of Structural §13.1.
AnnotationSubject and AnnotationValue mention AnonymousIndividual
directly. Its defining production AnonymousIndividual := nodeID is
in §13.2. Only Profiles §6.3 supplies that production. Accordingly,
the EL and QL exclusions of anonymous individuals in §§2.2.1 and
3.2.1 apply to annotation positions too. RL permits those occurrences.

The profile datatype restrictions apply wherever the Literal production
is used, including annotations. Bare IRIs in annotation positions do
not use the Datatype production. Lexical validity and the other DL
requirements on each source are separate in DL.SourceConditions.
-/
import L4Factoidal.OWL.ProfileSpec
import L4Factoidal.OWL.StructuralConditions

namespace L4Factoidal.OWL.Profiles
open L4Factoidal.RDF Struct Struct.Structural

namespace AnnotationRules

/-- The structural identity already expands a language-tagged string
to rdf:PlainLiteral. Reject direction-bearing terms outside OWL 2. -/
def allowedValue (allowed : String → Prop) : ValueId → Prop
  | .lit l => l.2 = none ∧ allowed l.1.1.val
  | .iri _ | .anon _ => True

def noAnonymous : ValueId → Prop
  | .anon _ => False
  | .iri _ | .lit _ => True

theorem literal_iff (allowed : String → Prop) (l : WfLiteral) :
    allowedValue allowed (valueId (.lit l)) ↔ LiteralAllowed allowed l := by
  simp only [valueId, allowedValue, literalId, DS.literalTerm, LiteralAllowed]
  cases l.val.direction <;> cases l.val.langTag <;> simp
  rfl

variable (subject : Individual → Prop) (value : ValueId → Prop)

/-- Annotation annotations use the same value grammar at every depth. -/
def tree (a : AnnotationId) : Prop :=
  Arity.AllNodes (Arity.node annotationView) (fun head _ => value head.2) a

/-- All axiom types may carry annotations. An annotation assertion
also has a subject and a value outside that collection. Its IRI subject
is represented by Individual.named in the shared syntax. -/
def onAxiom (a : AxiomId) : Prop :=
  (∀ ann, DL.Datatype.annotations a ann → tree value ann) ∧
  match a with
  | .annotationAssertion _ _ s v => subject s ∧ value v
  | _ => True

/-- The collection is per source, before any removal of annotations.
Structural §2.1 accounts for order and repetition in each collection. -/
def onSource (doc : DL.Source) : Prop :=
  (∀ a, (ontologyId doc).annotations a → tree value a) ∧
  (∀ a, (ontologyId doc).axioms a → onAxiom subject value a)

theorem tree_iff (anns : List Annotation) (p : WfIri) (v : AnnValue) :
    tree value (annotationId (.mk anns p v)) ↔
      value (valueId v) ∧ ∀ a ∈ anns, tree value (annotationId a) := by
  rw [tree, Arity.allNodes_iff]
  apply and_congr Iff.rfl
  constructor
  · exact fun h a ha => h _ ⟨a, ha, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩
    exact h a ha

theorem assertion_iff (anns : List Annotation) (p : WfIri) (s : Individual) (v : AnnValue) :
    onAxiom subject value (axiomId (.annotationAssertion anns p s v)) ↔
      (∀ a ∈ anns, tree value (annotationId a)) ∧ subject s ∧ value (valueId v) := by
  apply and_congr_left
  intro _
  constructor
  · exact fun h a ha => h _ ⟨a, ha, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩
    exact h a ha

theorem source_iff (doc : DL.Source) :
    onSource subject value doc ↔
      (∀ a, doc.annotations a → tree value (annotationId a)) ∧
      (∀ a, doc.axioms a → onAxiom subject value (axiomId a)) := by
  constructor
  · exact fun h => ⟨fun a ha => h.1 _ ⟨a, ha, rfl⟩, fun a ha => h.2 _ ⟨a, ha, rfl⟩⟩
  · rintro ⟨anns, axs⟩
    constructor
    · rintro _ ⟨a, ha, rfl⟩
      exact anns a ha
    · rintro _ ⟨a, ha, rfl⟩
      exact axs a ha

theorem congr {x y : DL.Source} (same : ontologyId x = ontologyId y) :
    onSource subject value x ↔ onSource subject value y := by
  unfold onSource
  rw [same]

end AnnotationRules

/-- Datatype restrictions on annotation literals in one source. -/
def Annotations (allowed : String → Prop) (doc : DL.Source) : Prop :=
  AnnotationRules.onSource (fun _ => True) (AnnotationRules.allowedValue allowed) doc

/-- The extra EL and QL condition on annotation subjects and values.
An IRI used as a subject need not be declared as a named individual. -/
def NamedAnnotations (doc : DL.Source) : Prop :=
  AnnotationRules.onSource Named AnnotationRules.noAnonymous doc

def EL.Annotations (doc : DL.Source) : Prop :=
  Profiles.Annotations (· ∈ elDatatypes) doc ∧ NamedAnnotations doc

def QL.Annotations (doc : DL.Source) : Prop :=
  Profiles.Annotations (· ∈ qlDatatypes) doc ∧ NamedAnnotations doc

def RL.Annotations (doc : DL.Source) : Prop :=
  Profiles.Annotations (· ∈ rlDatatypes) doc

theorem EL.annotations_iff_ql (doc : DL.Source) :
    EL.Annotations doc ↔ QL.Annotations doc := Iff.rfl

#print axioms AnnotationRules.literal_iff
#print axioms AnnotationRules.tree_iff
#print axioms AnnotationRules.assertion_iff
#print axioms AnnotationRules.source_iff
#print axioms AnnotationRules.congr
#print axioms EL.annotations_iff_ql

end L4Factoidal.OWL.Profiles
