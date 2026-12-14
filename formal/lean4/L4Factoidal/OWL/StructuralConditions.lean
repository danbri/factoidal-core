/-
OWL 2 Structural Specification (2012), §§3, 5, 7–11.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

The input consists of disambiguated structural objects with expanded
IRIs. Assumptions include the grammar and IRI validity of source terms.
The parameter standard supplies the lexical and value semantics of §4.
Its list of names alone cannot establish those semantics.
-/
import L4Factoidal.OWL.GlobalRestrictions
import L4Factoidal.OWL.DirectScope

namespace L4Factoidal.OWL.Struct.DL
open Structural L4Factoidal.RDF

abbrev Source := OntologyDen Axiom Annotation

variable {V : Type} (standard : DS.DatatypeMap V)

/-- Use the literal and facet requirements of DirectScope without a
finite signature or a requirement to predeclare every individual.
Typing and reserved vocabulary are checked independently. -/
def allNames : DS.Vocabulary standard where
  classes _ := True
  objects _ := True
  data _ := True
  individuals _ := True
  datatypes _ := True
  hasThing := trivial
  hasNothing := trivial
  hasTopObject := trivial
  hasBottomObject := trivial
  hasTopData := trivial
  hasBottomData := trivial
  hasLiteral := trivial
  hasNames _ := trivial

/-- §5.7 also applies in annotation positions that add no Direct
Semantics truth conditions. The second component excludes directed
RDF 1.2 language strings. -/
def ValueAllowed : ValueId → Prop
  | .iri _ | .anon _ => True
  | .lit l => l.2 = none ∧ standard.lexicalSpace l.1.1 l.1.2

def AnnotationAllowed (a : AnnotationId) : Prop :=
  Arity.AllNodes (Arity.node annotationView)
    (fun head _ => Permitted .annotationProperty head.1 ∧ ValueAllowed standard head.2) a

def AxiomAnnotations (a : AxiomId) : Prop :=
  (∀ ann, Datatype.annotations a ann → AnnotationAllowed standard ann) ∧
  match a with
  | .annotationAssertion _ _ _ v => ValueAllowed standard v
  | _ => True

/-- Conditions checked per source. Arities include the explicit
chain production. Scope with allNames checks logical literals and
datatype-specific facet pairs. Separate conditions on the axiom
closure cover declarations, reserved entity IRIs and §11. -/
structure SourceConditions (doc : Source) : Prop where
  header : Header doc
  arity : Arity.ontology doc
  logical : ∀ a, doc.axioms a → DS.Scope.axiom (allNames standard) a
  annotations : ∀ a, doc.annotations a → AnnotationAllowed standard (annotationId a)
  onAxioms : ∀ a, doc.axioms a → AxiomAnnotations standard (axiomId a)

/-- §3.4 version compatibility is a SHOULD condition. The role of
incompatibleWith here is distinct from logical inconsistency. -/
def ConflictingVersions (a b : Source) : Prop :=
  (∃ i, a.iri = some i ∧ b.iri = some i ∧ a.versionIri ≠ b.versionIri) ∨
  ∃ anns p i, a.annotations (.mk anns p (.iri i)) ∧
    p.val = Profiles.nsOwl ++ "incompatibleWith" ∧
    (b.iri = some i ∨ b.versionIri = some i)

theorem ValueAllowed.literal_iff (l : WfLiteral) :
    ValueAllowed standard (.lit (literalId l)) ↔ (allNames standard).literals l := by
  simp only [ValueAllowed, literalId, DS.Vocabulary.literals, DS.DatatypeMap.value,
    DS.DatatypeMap.lexicalSpace]
  cases h : l.val.direction <;> simp

#print axioms ValueAllowed.literal_iff
end L4Factoidal.OWL.Struct.DL
