/-
OWL 2 Profiles §4.3, Table 3. OWL 2 Conformance §2.2.1.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Entailment_Checker

An RDF 2004 input is a set of ordinary triples. The first-order
interpretation of T admits every domain element in each of its three
places. No finite carrier, active-domain restriction, unique name
assumption or special meaning for owl:sameAs is presupposed.
-/
import L4Factoidal.RDF.Spec2004Terms
import L4Factoidal.OWL.RLCollection

namespace L4Factoidal.OWL.RL.FO
open L4Factoidal.RDF Spec2004

structure Model (D : Type) where
  iri : WfIri → D
  plain : Plain → D
  typed : Typed → D
  T : D → D → D → Prop

variable {D : Type}

namespace Model
variable (m : Model D)

/-- Table 3 exhibits at least one cell. A fresh variable may denote
an already visited cell. There can be multiple readings of one head. -/
inductive LIST : D → List D → Prop where
  | single {h a} (first : m.T h (m.iri rdfFirst) a)
      (last : m.T h (m.iri rdfRest) (m.iri rdfNil)) : LIST h [a]
  | cons {h a z as} (first : m.T h (m.iri rdfFirst) a)
      (rest : m.T h (m.iri rdfRest) z) (tail : LIST z as) : LIST h (a :: as)

theorem LIST.nonempty {h : D} {xs : List D} (r : m.LIST h xs) : xs ≠ [] := by
  cases r <;> simp

/-- The edge conjunction in prp-spo2. Its list premise independently
requires a nonempty sequence. -/
inductive Path : List D → D → D → Prop where
  | nil (x : D) : Path [] x x
  | cons {p ps x y z} (edge : m.T x p y) (tail : Path ps y z) : Path (p :: ps) x z

def subject (a : BNodeId → D) : Subject → D
  | .iri i => m.iri i
  | .bnode b => a b

def object (a : BNodeId → D) : Object → D
  | .iri i => m.iri i
  | .bnode b => a b
  | .plain l => m.plain l
  | .typed l => m.typed l

def atom (a : BNodeId → D) (t : Statement) : Prop :=
  m.T (m.subject a t.s) (m.iri t.p) (m.object a t.o)

/-- FO(G). All occurrences of the same blank in G share a witness.
Different graph sentences may choose different witnesses. -/
def Satisfies (g : Graph2004) : Prop := ∃ a, ∀ t, g t → m.atom a t

theorem satisfies_union (g h : Graph2004) :
    m.Satisfies (g.union h) ↔ ∃ a, (∀ t, g t → m.atom a t) ∧ ∀ t, h t → m.atom a t := by
  constructor
  · rintro ⟨a,ok⟩
    exact ⟨a,fun t ht => ok t (.inl ht),fun t ht => ok t (.inr ht)⟩
  · rintro ⟨a,l,r⟩
    exact ⟨a,fun t ht => ht.elim (l t) (r t)⟩

theorem restrict {g h : Graph2004} (sub : g.Subset h) (holds : m.Satisfies h) :
    m.Satisfies g := by
  obtain ⟨a,ok⟩ := holds
  exact ⟨a,fun t h => ok t (sub t h)⟩

end Model
#print axioms Model.LIST.nonempty
#print axioms Model.satisfies_union
#print axioms Model.restrict
end L4Factoidal.OWL.RL.FO
