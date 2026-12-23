/-
OWL 2 Structural Specification, second edition, §§3, 5.8 and 11.2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

Separate the requirements on all axiom closures from those that
still require a datatype map or the resolution of a document IRI.
The anonymous individual theorem relies on standardisation apart.
-/
import L4Factoidal.OWL.FamilyAnonymous

namespace L4Factoidal.OWL.Struct.DL.Family
open Structural Imports

variable {Id V : Type} (F : Family Id) (root : Id)

def AllGlobal : Prop :=
  ∀ o, Closure F.edge root o → Global (F.identities o)

def AllClosures : Prop :=
  ∀ o, Closure F.edge root o → ClosureConditions (F.identities o)

def Resolved : Prop :=
  ∀ o, Closure F.edge root o → ∀ i, (F.doc o).imports i → ∃ p, F.resolve i = some p

/-- Lexical spaces and facets remain parameters of the source
conditions. Validating a reference map itself is a separate duty. -/
structure MapConditions (standard : DS.DatatypeMap V) : Prop where
  names : standard.names = StandardDatatype
  logical : ∀ o, Closure F.edge root o → ∀ a, (F.doc o).axioms a →
    DS.Scope.axiom (allNames standard) a
  annotations : ∀ o, Closure F.edge root o → ∀ a, (F.doc o).annotations a →
    AnnotationValues standard (annotationId a)
  onAxioms : ∀ o, Closure F.edge root o → ∀ a, (F.doc o).axioms a →
    AxiomAnnotations standard (axiomId a)

/-- Checking the five root restrictions suffices provided each
imported closure still supplies its own datatype definitions. -/
theorem allGlobal_iff :
    F.AllGlobal root ↔ TopData (F.identities root) ∧
      (∀ o, Closure F.edge root o → ∀ d, Datatype.occurs (F.identities o) d →
        Datatype.Classified StandardDatatype (F.identities o) d) ∧
      Datatype.Ordered (F.identities root) ∧
      SimplePositions (Simple (F.identities root)) (F.identities root) ∧
      Regular (F.identities root) ∧ Anonymous (F.identities root) := by
  constructor
  · intro all
    have h := all root .self
    exact ⟨h.topData,fun o p => (all o p).datatypes.1,h.datatypes.2,
      h.roles,h.hierarchy,h.anonymous⟩
  · rintro ⟨top,defs,order,roles,hier,anon⟩ o path
    have sub := identities_subset path
    exact ⟨top.subset sub,⟨defs o path,order.subset sub⟩,
      roles.weaken sub (fun _ hp => hp.antitone sub),hier.subset sub,
      anonymous_imported path anon⟩

theorem allClosures_iff :
    F.AllClosures root ↔
      (∀ k i, Occurs (F.identities root) k i → Permitted k i) ∧
      (∀ o, Closure F.edge root o → Typing (F.identities o)) ∧ F.AllGlobal root := by
  constructor
  · intro h
    exact ⟨(h _ .self).entities,fun _ p => (h _ p).typing,fun _ p => (h _ p).global⟩
  · rintro ⟨e,t,g⟩ o path
    exact ⟨fun _ _ ⟨a,mem,h⟩ => e _ _ ⟨a,identities_subset path a mem,h⟩,t o path,g o path⟩

/-- Exactly the part independent of the map and document lookup. -/
structure StructuralConditions : Prop where
  headers : ∀ o, Closure F.edge root o → Header (F.doc o)
  annotationNames : ∀ o, Closure F.edge root o →
    ∀ a, (ontologyId (F.doc o)).annotations a → AnnotationNames a
  arity : ∀ o, Closure F.edge root o → Arity.ontology (F.doc o)
  closures : F.AllClosures root

theorem conditions_iff_structural (standard : DS.DatatypeMap V) :
    F.Conditions standard root ↔
    F.StructuralConditions root ∧ F.Resolved root ∧ F.MapConditions root standard := by
  constructor
  · intro h
    have s := h.syntaxFacts
    have r := (conditions_split.mp h).2
    exact ⟨⟨s.headers,s.annotationNames,s.arity,fun _ path => (h.sources _ path).closure⟩,
      r.resolved,⟨r.names,r.logical,r.annotations,r.onAxioms⟩⟩
  · rintro ⟨s,res,m⟩
    refine ⟨m.names,?_⟩
    intro o path
    exact ⟨res o path,⟨s.headers o path,s.arity o path,m.logical o path,
      fun a h => annotationAllowed_iff.mpr ⟨s.annotationNames o path _ ⟨a,h,rfl⟩,
        m.annotations o path a h⟩,m.onAxioms o path⟩,s.closures o path⟩

#print axioms allGlobal_iff
#print axioms allClosures_iff
#print axioms conditions_iff_structural
end L4Factoidal.OWL.Struct.DL.Family
