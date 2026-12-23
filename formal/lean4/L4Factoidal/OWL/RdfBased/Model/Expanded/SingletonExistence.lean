/-
OWL 2 RDF-Based Semantics (2012), Table 5.6.
Here owl:someValuesFrom denotes the subclass relation. The only node
with an owl:onProperty edge is the class {rdf:nil}. Every filler of
that restriction therefore contains rdf:nil, and its only successor
is rdf:nil itself. This choice is local to the interpretation.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonProperties
import L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonBasis

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonRole
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit
local notation "J" => interp lit

open Spec2004

theorem restrictions (ns : NonnegativeValues J) : RestrictionTables J ns where
  someValues z c p someEdge onP x := by
    obtain ⟨rfl,rfl⟩ := (link lit z p).mp onP
    have sub := ((Expanded.relations lit).subClassOf (cls 8) c).mp someEdge
    constructor
    · intro hx
      obtain rfl := (ClassList.exactlyNil lit x).mp hx
      exact ⟨nil,(loop lit _ _).mpr ⟨rfl,rfl⟩,sub.2.2 nil hx⟩
    · rintro ⟨y,hxy,_⟩
      exact (ClassList.exactlyNil lit x).mpr ((loop lit x y).mp hxy).1
  allValues _ _ _ e _ := (no_link lit _ _ e).elim
  hasValue _ _ _ e _ := (no_link lit _ _ e).elim
  hasSelf _ _ _ e _ := (no_link lit _ _ e).elim
  cardinality b _ _ _ e _ := by cases b <;> exact (no_link lit _ _ e).elim
  onClass b _ _ _ _ e _ := by cases b <;> exact (no_link lit _ _ e).elim
  onData b _ _ _ _ e _ := by cases b <;> exact (no_link lit _ _ e).elim

variable {A : Type} {D : Rdf2004.Specification A} {P : Plain → Prop} {e : A → U M}

theorem carrier (b : Basis D P J e) (multiple : Bool) :
    Carrier D P multiple J (b.parameters multiple) e where
  toGround := b.toGround
  values := b.realises multiple
  mode := EmptySequences.mode J multiple
  tables := {
    vocabulary := by
      change VocabularyTables J (EmptySequences.tuples J multiple).isSome
      rw [EmptySequences.mode]
      exact vocabulary lit multiple
    boolean := boolean lit
    restrictions := restrictions lit b.numbers
    multiple := fun _ _ => {
      someValues := fun _ _ _ _ _ _ _ on => (no_link lit _ _ on).elim
      allValues := fun _ _ _ _ _ _ _ on => (no_link lit _ _ on).elim
    }
    facets := fun _ _ _ _ _ base => (no_link lit _ _ base).elim
    relations := relations lit
    properties := properties lit
  }

theorem interpretation (b : Basis D P J e) (multiple : Bool) :
    Rdf2004.Interpretation D multiple (scope D P) (assignment (i := J) D e)
      (b.parameters multiple) e :=
  (carrier lit b multiple).complete

#print axioms restrictions
#print axioms carrier
#print axioms interpretation
end L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonRole
