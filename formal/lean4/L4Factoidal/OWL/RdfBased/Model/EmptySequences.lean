/-
OWL 2 RDF-Based Semantics (2012), §5 sequence expressions,
Tables 5.6 and 5.7.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

When rdf:first has empty extension, only the empty sequence can
occur. The optional tuple clauses require a positive length. The
datatype restriction clause still applies at rdf:nil.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.Model.EmptySequences
open L4Factoidal.RDF RL RestrictionTables

def Empty (i : RDF.Interp) : Prop := ∀ x y, ¬ i.iext (i.iIri rdfFirst) x y

variable {i : RDF.Interp}

theorem only_nil (h : Empty i) {s : i.idom} {xs : List i.idom} (read : SeqIs i s xs) :
    s = i.iIri rdfNil ∧ xs = [] := by
  cases xs with
  | nil => exact ⟨read,rfl⟩
  | cons x xs =>
    obtain ⟨_,edge,_⟩ := read
    exact (h s x edge).elim

/-- One possible extension uses pointwise membership. Its unary
case agrees with the class extension in the supplied interpretation. -/
def tuple (i : RDF.Interp) : TupleExtension i where
  member c _ ys := ∀ j, icext i (ys j) c
  unary c ys := by
    refine ⟨fun h => h 0,fun h j => ?_⟩
    have eq : j = 0 := Fin.ext (by omega)
    exact eq ▸ h

def tuples (i : RDF.Interp) (multiple : Bool) : Option (TupleExtension i) :=
  if multiple then some (tuple i) else none

theorem mode (i : RDF.Interp) (multiple : Bool) :
    (tuples i multiple).isSome = multiple := by cases multiple <;> rfl

/-- The result holds for every tuple interpretation satisfying the
unary law, independently of the chosen higher arities. -/
theorem onProperties (h : Empty i) (t : TupleExtension i) : OnProperties i t where
  someValues _ _ _ _ read ne := (ne (only_nil h read).2).elim
  allValues _ _ _ _ read ne := (ne (only_nil h read).2).elim

/-- The conjunction of zero facet tests is true for every value.
Consequently a restriction with that list has the base extension. -/
def EmptyRestriction (i : RDF.Interp) : Prop :=
  ∀ z d, i.iext (i.iIri VocabularyTables.owlOnDatatype) z d →
    i.iext (i.iIri VocabularyTables.owlWithRestrictions) z (i.iIri rdfNil) →
    ∀ x, icext i x z ↔ icext i x d

theorem facet_iff (h : Empty i) (F : Facets i) : FacetTable i F ↔ EmptyRestriction i := by
  constructor
  · intro table z d base restrictions
    exact table.empty base restrictions rfl
  · intro empty z d s nodes read base restrictions
    obtain ⟨rfl,rfl⟩ := only_nil h read
    intro f v _ _
    refine ⟨fun j => j.elim0,fun x => ?_⟩
    exact (empty z d base restrictions x).trans (and_iff_left (fun j => j.elim0)).symm

#print axioms only_nil
#print axioms tuple
#print axioms mode
#print axioms onProperties
#print axioms facet_iff
end L4Factoidal.OWL.RdfBased.Model.EmptySequences
