/-
Proof regressions for graph quantification, Tables 3–9 and the
first-order canonical model. No calls to the rule engine or parser.
-/
import L4Factoidal.OWL.RLGraphTheory
import L4Factoidal.OWL.RLCheckerTheory

namespace L4Factoidal.OWL.RL.FO.Tests
open L4Factoidal.RDF Spec2004
open RdfBased.Rdf2004 (Specification)
open Graph2004 (singleton)

/-- A first-order structure for testing FO(G) in isolation. -/
private def diagonal : Model Bool where
  iri i := decide (i = owlThing)
  typed _ := false
  plain _ := false
  T s p _ := s = p

private def occurrence (p : WfIri) : Graph2004 :=
  singleton ⟨.bnode "x",p,.iri owlThing⟩

private theorem separate (p : WfIri) : diagonal.Satisfies (occurrence p) := by
  refine ⟨fun _ => diagonal.iri p,?_⟩
  rintro _ rfl
  rfl

theorem merge_not_union :
    diagonal.Satisfies ((occurrence owlThing).merge (occurrence owlNothing)) ∧
    ¬ diagonal.Satisfies ((occurrence owlThing).union (occurrence owlNothing)) := by
  refine ⟨(diagonal.merge (Graph2004.merge_spec _ _)).mpr ⟨separate _,separate _⟩,?_⟩
  rintro ⟨a,sat⟩
  have l : a "x" = true := sat _ (.inl rfl)
  have r : a "x" = false := sat _ (.inr rfl)
  exact Bool.noConfusion (l.symm.trans r)

variable {A D : Type} {d : Specification A} {m : Model D} {p x u : WfIri}

theorem repeated (e : Equality m) {s a b y : D}
    (decl : m.T s (m.iri rdfType) (m.iri owlAllDifferent))
    (members : m.T s (m.iri owlMembers) a)
    (f : m.T a (m.iri rdfFirst) y) (r : m.T a (m.iri rdfRest) b)
    (g : m.T b (m.iri rdfFirst) y) (n : m.T b (m.iri rdfRest) (m.iri rdfNil)) :
    False :=
  e.distinct decl members (.cons f r (.single g n)) (.first (by simp))

/-- A typed literal can occur as a subject in the inferred T atom.
The input graph itself has only ordinary RDF subjects. -/
theorem range_clash {l : Typed} {v : A} (val : Value d (.typed l) v)
    (supported : Supported u) (outside : ¬ Contains d u v) :
    ¬ Consistent d ((singleton ⟨.iri p,rdfsRange,.iri u⟩).union
      (singleton ⟨.iri x,p,.typed l⟩)) := by
  rintro ⟨D,m,r,_,a,sat⟩
  apply r.datatypes.dtNotType val supported outside
  exact r.properties.prpRng (p := m.iri p) (x := m.iri x) (sat _ (.inl rfl)) (sat _ (.inr rfl))

theorem functional_clash {l k : Typed} {v w : A}
    (left : Value d (.typed l) v) (right : Value d (.typed k) w) (ne : v ≠ w) :
    ¬ Consistent d ((singleton ⟨.iri p,rdfType,.iri owlFunctionalProperty⟩).union
      ((singleton ⟨.iri x,p,.typed l⟩).union (singleton ⟨.iri x,p,.typed k⟩))) := by
  rintro ⟨D,m,r,_,a,sat⟩
  apply ne
  apply (r.datatypes.same_iff r.equality left right).mp
  exact r.properties.prpFp (p := m.iri p) (x := m.iri x)
    (sat _ (.inl rfl)) (sat _ (.inr (.inl rfl))) (sat _ (.inr (.inr rfl)))

theorem same_value {l : Plain} {k : Typed} {v : A}
    (left : Value d (.plain l) v) (right : Value d (.typed k) v) :
    Consequence d (singleton ⟨.iri x,p,.plain l⟩) (singleton ⟨.iri x,p,.typed k⟩) := by
  rintro D m r _ ⟨a,sat⟩
  refine ⟨a,?_⟩
  rintro _ rfl
  exact r.equality.eqRepO (r.datatypes.dtEq left right) (sat _ rfl)

/-- The inconsistent case produces a total canonical relation and
never supplies a spurious model of R. -/
theorem impossible_case (d : Specification A) (g : Graph2004) :
    (canonical d impossible).Satisfies g ∧ ¬ Rules d (canonical d impossible) := by
  have no : ¬ Consistent d impossible :=
    fun ok => consistent_iff.mp ok (Consequence.of_subset (fun _ t => t))
  refine ⟨canonical.consequence_iff.mp ?_,fun r => no (canonical.rules_iff.mp r)⟩
  exact fun m r x sat => (no ⟨_,m,r,x,sat⟩).elim

#print axioms merge_not_union
#print axioms repeated
#print axioms range_clash
#print axioms functional_clash
#print axioms same_value
#print axioms impossible_case
end L4Factoidal.OWL.RL.FO.Tests
