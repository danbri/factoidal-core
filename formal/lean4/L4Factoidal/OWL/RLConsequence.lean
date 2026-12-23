/-
OWL 2 Profiles §4.3 and Conformance §2.2.1 (2009 and 2012).
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Entailment_Checker

First-order consequence from the published RL/RDF rules. An optional
additional theory can include the RDF and RDFS axioms and further rules
discussed after Table 9. The recommendation about Unknown uses R itself.
-/
import L4Factoidal.OWL.RLEqualityTheory
import L4Factoidal.OWL.RLPropertyTheory
import L4Factoidal.OWL.RLClassTheory

namespace L4Factoidal.OWL.RL.FO
open L4Factoidal.RDF Spec2004 RdfBased.Rdf2004

variable {A D : Type}

structure Rules (d : Specification A) (m : Model D) : Prop where
  equality : Equality m
  properties : Properties m
  classes : Classes m
  classAxioms : ClassAxioms m
  datatypes : Datatypes d m
  schema : Schema m

/-- Tables 4 and 5. An equality between the sources of two entries
in a disjoint group would give prp-adp two occurrences of the same
pair. The targets only need to be related by owl:sameAs. This is a
constraint on models, with no rule head asserting owl:differentFrom. -/
theorem Rules.disjoint_sources {m : Model D} {d : Specification A} (r : Rules d m)
    {g h p q a b x y : D} {ps : List D}
    (group : m.T g (m.iri rdfType) (m.iri owlAllDisjointProperties))
    (link : m.T g (m.iri owlMembers) h) (list : m.LIST h ps) (pair : Earlier p q ps)
    (left : m.T a p x) (right : m.T b q y) (shared : m.same x y) :
    ¬ m.same a b ∧ a ≠ b := by
  have separate : ¬ m.same a b := fun eq =>
    r.properties.prpAdp group link list pair
      (r.equality.eqRepS eq (r.equality.eqRepO shared left)) right
  exact ⟨separate, fun eq => by subst b; exact separate (r.equality.eqRef left).1⟩

#print axioms Rules.disjoint_sources

/-- Additional first-order conditions chosen by a particular implementation. -/
abbrev Extra := ∀ {D : Type}, Model D → Prop

def published : Extra := fun _ => True

def Consequence (d : Specification A) (g h : Graph2004) (extra : Extra := published) : Prop :=
  ∀ {D : Type} (m : Model D), Rules d m → extra m → m.Satisfies g → m.Satisfies h

def Consistent (d : Specification A) (g : Graph2004) (extra : Extra := published) : Prop :=
  ∃ (D : Type) (m : Model D), Rules d m ∧ extra m ∧ m.Satisfies g

variable {g h k : Graph2004} {d : Specification A} {extra : Extra}

/-- A stronger theory can add consequences. Reversing this implication
would require a separate conservativity argument. -/
theorem Consequence.strengthen {more : Extra}
    (stronger : ∀ {D} (m : Model D), more m → extra m)
    (proof : Consequence d g h extra) : Consequence d g h more :=
  fun m r ex => proof m r (stronger m ex)

theorem Consequence.of_subset (sub : h.Subset g) : Consequence d g h extra :=
  fun m _ _ => m.restrict sub

theorem Consequence.trans (left : Consequence d g h extra) (right : Consequence d h k extra) :
    Consequence d g k extra :=
  fun m r ex sat => right m r ex (left m r ex sat)

theorem Consequence.consistent (ent : Consequence d g h extra) (con : Consistent d g extra) :
    Consistent d h extra := by
  obtain ⟨D,m,r,x,sat⟩ := con
  exact ⟨D,m,r,x,ent m r x sat⟩

theorem countermodel_iff : ¬ Consequence d g h extra ↔
    ∃ (D : Type) (m : Model D), Rules d m ∧ extra m ∧ m.Satisfies g ∧ ¬ m.Satisfies h := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro absent
    exact no fun {D} m rules ok sat =>
      Classical.byContradiction fun bad => absent ⟨D,m,rules,ok,sat,bad⟩
  · rintro ⟨D,m,rules,ok,sat,bad⟩ ent
    exact bad (ent m rules ok sat)

/-- The contradiction used for consistency reduction is an ordinary
RDF graph. The cls-nothing2 rule rules it out in every model. -/
def impossible : Graph2004 :=
  Graph2004.singleton ⟨.iri owlThing,rdfType,.iri owlNothing⟩

theorem consistent_iff : Consistent d g extra ↔ ¬ Consequence d g impossible extra := by
  rw [countermodel_iff]
  constructor
  · rintro ⟨D,m,r,x,sat⟩
    refine ⟨D,m,r,x,sat,?_⟩
    rintro ⟨a,bad⟩
    exact r.classes.clsNothing2 (x := m.iri owlThing) (bad _ rfl)
  · rintro ⟨D,m,r,x,sat,_⟩
    exact ⟨D,m,r,x,sat⟩

#print axioms Consequence.strengthen
#print axioms Consequence.of_subset
#print axioms Consequence.trans
#print axioms Consequence.consistent
#print axioms countermodel_iff
#print axioms consistent_iff
end L4Factoidal.OWL.RL.FO
