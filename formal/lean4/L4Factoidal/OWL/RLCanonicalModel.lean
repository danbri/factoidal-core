/-
A canonical model theorem for the OWL 2 RL/RDF rules (§4.3).

Use the RDF names and a separate witness symbol per premise blank
as the carrier. Interpret T by truth under every interpretation of the
symbols that satisfies R and the premise. The Horn preservation proofs
show that the result is itself a model whenever any such model exists.
This is a semantic construction, independent of materialisation.
-/
import L4Factoidal.OWL.RLEqualityPullback
import L4Factoidal.OWL.RLPropertyPullback
import L4Factoidal.OWL.RLClassPullback

namespace L4Factoidal.OWL.RL.FO
open L4Factoidal.RDF Spec2004 RdfBased.Rdf2004
variable {A D : Type} {d : Specification A} {g h : Graph2004}

theorem Pullback.closed {m : Model D} (c : Pullback d m) : Rules d m :=
  ⟨c.equality,c.properties,c.classes,c.classAxioms,c.datatypes,c.schema⟩

/-- A model together with one actual choice of the premise witnesses. -/
structure Instance (d : Specification A) (g : Graph2004) where
  carrier : Type
  model : Model carrier
  rules : Rules d model
  assignment : BNodeId → carrier
  premise : ∀ t, g t → model.atom assignment t

theorem inhabited_iff : Nonempty (Instance d g) ↔ Consistent d g := by
  constructor
  · rintro ⟨i⟩
    exact ⟨_,i.model,i.rules,trivial,i.assignment,i.premise⟩
  · rintro ⟨D,m,r,_,a,ok⟩
    exact ⟨⟨D,m,r,a,ok⟩⟩

def Instance.eval (i : Instance d g) : Object → i.carrier := i.model.object i.assignment

/-- A relation on symbols. The predicate, as well as both arguments,
can be a witness symbol or a literal. -/
abbrev Relation := Object → Object → Object → Prop

def onSymbols (r : Relation) : Model Object where
  iri := .iri
  plain := .plain
  typed := .typed
  T := r

def Closed (d : Specification A) (g : Graph2004) (r : Relation) : Prop :=
  Rules d (onSymbols r) ∧ ∀ t, g t → (onSymbols r).atom Object.bnode t

/-- Include constants of all literal forms, including those that do
not occur in the given graphs. Blank labels here are witness symbols
only and never logical constants of the query. -/
def canonical (d : Specification A) (g : Graph2004) : Model Object :=
  onSymbols fun s p o => ∀ i : Instance d g, i.model.T (i.eval s) (i.eval p) (i.eval o)

namespace canonical
def family (i : Instance d g) : Pullback d (canonical d g) where
  Index := Instance d g
  point := i
  carrier := Instance.carrier
  target := Instance.model
  rules := Instance.rules
  f := Instance.eval
  iri _ _ := rfl
  plain _ _ := rfl
  typed _ _ := rfl
  atom := Iff.rfl

/-- Every model of the premise and rules receives a map preserving
all atoms, with the prescribed values of the premise witnesses. -/
theorem atom (a : BNodeId → Object) (t : Statement) :
    (canonical d g).atom a t ↔ ∀ i : Instance d g, i.model.atom (i.eval ∘ a) t := by
  obtain ⟨s,p,o⟩ := t
  cases s <;> cases o <;> rfl

theorem premise (d : Specification A) (g : Graph2004) :
    (canonical d g).Satisfies g :=
  ⟨Object.bnode,fun t ht => (atom _ _).mpr fun i => i.premise t ht⟩

/-- When there is no model the defining universal relation contains
every triple, including the forbidden type owl:Nothing. -/
theorem rules_iff : Rules d (canonical d g) ↔ Consistent d g := by
  constructor
  · exact fun r => ⟨_,_,r,trivial,premise d g⟩
  · intro ok
    obtain ⟨i⟩ := inhabited_iff.mpr ok
    exact (family i).closed

theorem universal (sat : (canonical d g).Satisfies h) : Consequence d g h := by
  obtain ⟨a,ok⟩ := sat
  rintro E m r _ ⟨b,hb⟩
  let i : Instance d g := ⟨E,m,r,b,hb⟩
  exact ⟨i.eval ∘ a,fun t ht => (atom _ _).mp (ok t ht) i⟩

/-- The inconsistent case is covered without mistaking the total
relation for a model of the rules. -/
theorem consequence_iff : Consequence d g h ↔ (canonical d g).Satisfies h := by
  refine ⟨fun ent => ?_,universal⟩
  by_cases ok : Consistent d g
  · exact ent _ (rules_iff.mpr ok) trivial (premise d g)
  · exact ⟨Object.bnode,fun t _ => (atom _ t).mpr fun i =>
      (ok (inhabited_iff.mp ⟨i⟩)).elim⟩

/-- One substitution for all goal blanks suffices uniformly across
all models and all premise witnesses. -/
theorem uniform_iff : Consequence d g h ↔
    ∃ a : BNodeId → Object, ∀ i : Instance d g, ∀ t, h t → i.model.atom (i.eval ∘ a) t := by
  rw [consequence_iff]
  constructor
  · rintro ⟨a,ok⟩
    exact ⟨a,fun i t ht => (atom a t).mp (ok t ht) i⟩
  · rintro ⟨a,ok⟩
    exact ⟨a,fun t ht => (atom a t).mpr fun i => ok i t ht⟩

theorem countermodel_iff : ¬ Consequence d g h ↔
    Rules d (canonical d g) ∧ ¬ (canonical d g).Satisfies h := by
  constructor
  · intro no
    obtain ⟨E,m,r,x,sat,_⟩ := FO.countermodel_iff.mp no
    exact ⟨rules_iff.mpr ⟨E,m,r,x,sat⟩,fun h => no (universal h)⟩
  · exact fun ⟨_,no⟩ e => no (consequence_iff.mp e)

/-- The intersection characterisation needs no consistency hypothesis.
When there is no closed relation, both sides hold for every triple. -/
theorem least {r : Relation} (closed : Closed d g r) {s p o : Object}
    (ent : (canonical d g).T s p o) : r s p o := by
  let i : Instance d g := ⟨Object,onSymbols r,closed.1,Object.bnode,closed.2⟩
  have id : ∀ x, i.eval x = x := by intro x; cases x <;> rfl
  have hit := ent i
  rw [id,id,id] at hit
  exact hit

theorem closed_iff : Closed d g (canonical d g).T ↔ Consistent d g :=
  ⟨fun ok => rules_iff.mp ok.1,fun sat =>
    ⟨rules_iff.mpr sat,fun t ht => (atom _ _).mpr fun i => i.premise t ht⟩⟩

theorem intersection (s p o : Object) : (canonical d g).T s p o ↔
    ∀ r : Relation, Closed d g r → r s p o := by
  refine ⟨fun ent _ ok => least ok ent,fun all => ?_⟩
  exact fun i => all _ (closed_iff.mpr (inhabited_iff.mp ⟨i⟩)) i

/-- Restricting first-order countermodel search to relations on the
symbols loses no counterexamples. No finiteness bound is assumed. -/
theorem onSymbols_iff : Consequence d g h ↔
    ∀ r : Relation, Closed d g r → (onSymbols r).Satisfies h := by
  refine ⟨fun ent r closed => ent _ closed.1 trivial ⟨_,closed.2⟩,fun all => ?_⟩
  apply Classical.byContradiction
  intro no
  have bad := countermodel_iff.mp no
  exact bad.2 (all _ (closed_iff.mpr (rules_iff.mp bad.1)))

end canonical
#print axioms Pullback.closed
#print axioms inhabited_iff
#print axioms canonical.premise
#print axioms canonical.rules_iff
#print axioms canonical.consequence_iff
#print axioms canonical.uniform_iff
#print axioms canonical.countermodel_iff
#print axioms canonical.least
#print axioms canonical.closed_iff
#print axioms canonical.intersection
#print axioms canonical.onSymbols_iff
end L4Factoidal.OWL.RL.FO
