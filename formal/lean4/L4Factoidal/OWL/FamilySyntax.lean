/-
OWL 2 Structural Specification §§3, 5, 7–11, second edition.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Ontologies

Every imported ontology is subject to the conditions in §3. Entity
positions and forbidden uses of owl:topDataProperty are inherited
by subsets. A declaration required in a child closure can be present
only in its parent. Version recommendations have separate force.
-/
import L4Factoidal.OWL.DLImports
import L4Factoidal.OWL.TypingExtension

namespace L4Factoidal.OWL.Struct.DL
open Structural Imports L4Factoidal.RDF

variable {V Id : Type} {standard : DS.DatatypeMap V}

def AnnotationNames (a : AnnotationId) : Prop :=
  Arity.AllNodes (Arity.node annotationView) (fun h _ => Permitted .annotationProperty h.1) a

def AnnotationValues (standard : DS.DatatypeMap V) (a : AnnotationId) : Prop :=
  Arity.AllNodes (Arity.node annotationView) (fun h _ => ValueAllowed standard h.2) a

theorem annotationAllowed_iff {a : AnnotationId} :
    AnnotationAllowed standard a ↔ AnnotationNames a ∧ AnnotationValues standard a := by
  constructor
  · rintro ⟨S,mem,closed⟩
    exact ⟨⟨S,mem,fun x h => ⟨(closed x h).1.1,(closed x h).2⟩⟩,
      ⟨S,mem,fun x h => ⟨(closed x h).1.2,(closed x h).2⟩⟩⟩
  · rintro ⟨⟨S,mem,closed⟩,⟨T,hit,down⟩⟩
    exact ⟨fun x => S x ∧ T x,⟨mem,hit⟩,fun x h =>
      ⟨⟨(closed x h.1).1,(down x h.2).1⟩,fun y child =>
        ⟨(closed x h.1).2 y child,(down x h.2).2 y child⟩⟩⟩

/-- A cycle in any subset is already a cycle in the larger set.
By contrast, a definition required in the subset may be absent there. -/
theorem Datatype.Ordered.subset {ax bx : AxiomId → Prop} (ok : Datatype.Ordered ax)
    (sub : ∀ a, bx a → ax a) : Datatype.Ordered bx := by
  apply Datatype.ordered_iff_acyclic.mpr
  intro i cycle
  apply Datatype.ordered_iff_acyclic.mp ok i
  have up {x y} (path : Datatype.Path bx x y) : Datatype.Path ax x y := by
    induction path with
    | edge h =>
      obtain ⟨anns,r,defn,occ⟩ := h
      exact .edge ⟨anns,r,sub _ defn,occ⟩
    | trans _ _ a b => exact .trans a b
  exact up cycle

namespace Family
variable (F : Family Id) (root : Id)

/-- A subset of the mandatory conditions. Each ontology needs its
own header, ontology annotations, written arity and typed closure.
Checking only the axiom union would lose some of these requirements. -/
structure Syntax : Prop where
  headers : ∀ o, Closure F.edge root o → Header (F.doc o)
  annotationNames : ∀ o, Closure F.edge root o →
    ∀ a, (ontologyId (F.doc o)).annotations a → AnnotationNames a
  arity : ∀ o, Closure F.edge root o → Arity.ontology (F.doc o)
  entities : ∀ k i, Occurs (F.identities root) k i → Permitted k i
  topData : TopData (F.identities root)
  typing : ∀ o, Closure F.edge root o → Typing (F.identities o)
  definitions : ∀ o, Closure F.edge root o → ∀ d, Datatype.occurs (F.identities o) d →
    Datatype.Classified StandardDatatype (F.identities o) d
  ordering : Datatype.Ordered (F.identities root)

/-- The other mandatory conditions. In particular, regularity and
simple positions require the hierarchy over the same axiom closure.
A datatype name alone supplies no lexical or facet evidence. -/
structure FurtherConditions (standard : DS.DatatypeMap V) : Prop where
  names : standard.names = StandardDatatype
  resolved : ∀ o, Closure F.edge root o → ∀ i, (F.doc o).imports i → ∃ p, F.resolve i = some p
  logical : ∀ o, Closure F.edge root o → ∀ a, (F.doc o).axioms a →
    DS.Scope.axiom (allNames standard) a
  annotations : ∀ o, Closure F.edge root o → ∀ a, (F.doc o).annotations a →
    AnnotationValues standard (annotationId a)
  onAxioms : ∀ o, Closure F.edge root o → ∀ a, (F.doc o).axioms a →
    AxiomAnnotations standard (axiomId a)
  roles : SimplePositions (Simple (F.identities root)) (F.identities root)
  hierarchy : Regular (F.identities root)
  anonymous : ∀ o, Closure F.edge root o → Anonymous (F.identities o)

/-- The §3.1 convention restricted to a specified import closure.
Identities here are ontology identities, not the access IRIs of aliases. -/
def UniqueNames : Prop :=
  ∀ o p, Closure F.edge root o → Closure F.edge root p →
    ∀ i, (F.doc o).iri = some i → (F.doc p).iri = some i →
      (F.doc o).versionIri = (F.doc p).versionIri → o = p

variable {F root} {o p : Id}

theorem identities_subset (path : Closure F.edge root o) :
    ∀ a, F.identities o a → F.identities root a := by
  rintro _ ⟨a,⟨i,child,h⟩,rfl⟩
  exact ⟨a,⟨i,least path (fun _ _ h e => .step h e) _ child,h⟩,rfl⟩

theorem Syntax.imported (ok : F.Syntax root) (path : Closure F.edge root o) : F.Syntax o := by
  have up : ∀ j, Closure F.edge o j → Closure F.edge root j :=
    least path (fun _ _ h e => .step h e)
  exact ⟨fun j hj => ok.headers _ (up j hj),fun j hj => ok.annotationNames _ (up j hj),
    fun j hj => ok.arity _ (up j hj),
    fun _ _ ⟨a,mem,h⟩ => ok.entities _ _ ⟨a,identities_subset path a mem,h⟩,
    ok.topData.subset (identities_subset path),fun j hj => ok.typing _ (up j hj),
    fun j hj => ok.definitions _ (up j hj),ok.ordering.subset (identities_subset path)⟩

/-- Once the root is typed, each child's remaining §5.8.1 duty
is declaration coverage within that child's own imports closure. -/
theorem typing_iff_coverage :
    (∀ o, Closure F.edge root o → Typing (F.identities o)) ↔
    Typing (F.identities root) ∧ ∀ o, Closure F.edge root o → Covered (F.identities o) :=
  ⟨fun h => ⟨h _ .self,fun o path => (h o path).1⟩,fun h o path =>
    typing_iff.mpr ⟨h.2 o path,h.1.compatible.subset (identities_subset path)⟩⟩

theorem Conditions.syntaxFacts (h : F.Conditions standard root) : F.Syntax root := by
  refine ⟨fun _ path => (h.sources _ path).source.header,?_,
    fun _ path => (h.sources _ path).source.arity,h.atRoot.closure.entities,
    h.atRoot.closure.global.topData,fun _ path => (h.sources _ path).closure.typing,
    fun _ path => (h.sources _ path).closure.global.datatypes.1,h.atRoot.closure.global.datatypes.2⟩
  rintro o path _ ⟨a,mem,rfl⟩
  exact (annotationAllowed_iff.mp ((h.sources _ path).source.annotations a mem)).1

theorem conditions_split : F.Conditions standard root ↔
    F.Syntax root ∧ F.FurtherConditions root standard := by
  constructor
  · intro h
    exact ⟨h.syntaxFacts,h.names,fun _ path => (h.sources _ path).resolved,
      fun _ path => (h.sources _ path).source.logical,
      fun o path a mem => (annotationAllowed_iff.mp ((h.sources o path).source.annotations a mem)).2,
      fun _ path => (h.sources _ path).source.onAxioms,
      h.atRoot.closure.global.roles,h.atRoot.closure.global.hierarchy,
      fun _ path => (h.sources _ path).closure.global.anonymous⟩
  · rintro ⟨h,r⟩
    refine ⟨r.names,?_⟩
    intro o path
    have sub := identities_subset path
    exact ⟨r.resolved _ path,
      ⟨h.headers _ path,h.arity _ path,r.logical _ path,fun a mem => annotationAllowed_iff.mpr
        ⟨h.annotationNames o path _ ⟨a,mem,rfl⟩,r.annotations o path a mem⟩,
        r.onAxioms _ path⟩,
      ⟨(h.imported path).entities,h.typing _ path,
        ⟨h.topData.subset sub,⟨h.definitions o path,h.ordering.subset sub⟩,
          r.roles.weaken sub (fun _ hp => hp.antitone sub),
          r.hierarchy.subset sub,r.anonymous _ path⟩⟩⟩

/-- Together the two naming recommendations allow at most one
ontology with any given ontology IRI in this closure. No version
comparison alone excludes all pairs with the same IRI. -/
theorem UniqueNames.unique_series (unique : F.UniqueNames root) (compatible : F.Compatible root)
    (ho : Closure F.edge root o) (hp : Closure F.edge root p) {i : WfIri}
    (left : (F.doc o).iri = some i) (right : (F.doc p).iri = some i) : o = p := by
  apply unique _ _ ho hp i left right
  exact Classical.byContradiction fun ne => compatible _ _ ho hp (.inl ⟨i,left,right,ne⟩)

#print axioms Datatype.Ordered.subset
#print axioms annotationAllowed_iff
#print axioms identities_subset
#print axioms Syntax.imported
#print axioms typing_iff_coverage
#print axioms Conditions.syntaxFacts
#print axioms conditions_split
#print axioms UniqueNames.unique_series
end Family
end L4Factoidal.OWL.Struct.DL
