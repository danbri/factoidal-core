/-
OWL 2 Profiles §4.3, Tables 3–9 (2009 and 2012).
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules

A model of the rule theory on every forward translation of the
inconsistent_datatypes example. The rules use existing edges in
cls-svf and cls-avf. No rule in these tables demands an edge merely
because an individual belongs to an existential restriction.
This test of the rules makes no RL profile membership judgement.
-/
import L4Factoidal.OWL.RLConsistency
import L4Factoidal.OWL.MappingForwardData
import L4Factoidal.OWL.MappingForwardInputs

namespace L4Factoidal.OWL.RL.FO.ForwardModel
open L4Factoidal.RDF Spec2004 RdfBased.Rdf2004
open Mapping.ForwardData Mapping.ForwardData.Examples
open RdfBased.VocabularyTables (owlOntology owlNamedIndividual)
open EmptyModel (Node)

variable {A : Type} (d : Specification A)

/-- The example class and the anonymous restrictions denote the
universal class. The property dp retains the empty extension. -/
def iri (u : WfIri) : Node A :=
  match EmptyModel.name true u with
  | .bottom =>
    if u = owlOnProperty then .symbol 0 0
    else if u ∈ [owlSomeValuesFrom,owlAllValuesFrom] then .symbol 0 1
    else if u ∈ [rdfsSubPropertyOf,owlEquivalentProperty] then .same
    else if u ∈ [c,owlOntology,owlNamedIndividual,owlDatatypeProperty,owlRestriction]
      then .top
    else .bottom
  | other => other

def relation (x p y : Node A) : Prop :=
  match p with
  | .symbol 0 0 => x = .top ∧ y = .bottom
  | .symbol 0 1 => x = .top
  | _ => EmptyModel.relation d x p y

def model : Model (Node A) :=
  { EmptyModel.model d true with iri := iri, T := relation d }

/-- Model invariant.
Says: the data property has no successor from any source.
Does not say: each RL rule model has an empty data property. -/
theorem empty (x y : Node A) : ¬ (model d).T x ((model d).iri dp) y :=
  fun h => h

/-- Table 4.
Says: equality is interpreted by identity, even for predicates.
Does not say: different names must have different interpretations. -/
private theorem equality : Equality (model d) where
  eqRef := fun _ => ⟨rfl,rfl,rfl⟩
  eqSym := fun h => Eq.symm h
  eqTrans := fun a b => Eq.trans a b
  eqRepS := fun {x y _ _} eq h => (show x = y from eq) ▸ h
  eqRepP := fun {p q _ _} eq h => (show p = q from eq) ▸ h
  eqRepO := fun {x y _ _} eq h => (show x = y from eq) ▸ h
  eqDiff1 := fun {x y} eq diff => (show x ≠ y from diff) eq
  eqDiff2 := fun h => False.elim h
  eqDiff3 := fun h => False.elim h

/-- Table 8.
Says: all supported datatype names and literal values retain their
interpretation in the basic rule model.
Does not say: the two datatype extensions intersect. -/
private theorem datatypes : Datatypes d (model d) := by
  have lit {l : LiteralName} {v : A} (ok : Value d l v) :
      (model d).literal l = .value v := by
    cases l <;> exact EmptyModel.literal d true ok
  have datatype {u : WfIri} (ok : Supported u) : (model d).iri u = .datatype u := by
    change iri u = _
    unfold iri
    rw [show (EmptyModel.name true u : Node A) = .datatype u from EmptyModel.datatype d true ok]
  exact {
    dtType1 := fun _ => trivial
    dtType2 := fun val ok mem => by
      rw [lit val,datatype ok]
      exact (EmptyModel.type_value d true).mpr mem
    dtEq := fun left right => (lit left).trans (lit right).symm
    dtDiff := fun left right ne => by
      rw [lit left,lit right]
      exact fun eq => ne (Node.value.inj eq)
    dtNotType := fun val ok no edge => by
      rw [lit val,datatype ok] at edge
      exact no ((EmptyModel.type_value d true).mp edge) }

/-- Table 5.
Says: subproperty and equivalent-property triples express identity.
Does not say: the rule theory requires that interpretation. -/
private theorem properties : Properties (model d) := by
  constructor <;> try exact fun h => False.elim h
  case prpAp => exact fun _ => trivial
  case prpSpo1 | prpEqp1 => exact fun {p q _ _} eq h => (show p = q from eq) ▸ h
  case prpEqp2 => exact fun {p q _ _} eq h => (show q = p from Eq.symm eq) ▸ h

/-- Table 6.
Says: no edge triggers either kind of restriction.
Does not say: there are no instances of the restriction classes. -/
private theorem classes : Classes (model d) := by
  constructor <;> try exact fun h => False.elim h
  case clsThing | clsNothing1 => exact trivial
  case clsSvf1 | clsSvf2 =>
    exact fun _ role edge => by
      rw [role.2] at edge
      exact False.elim edge
  case clsAvf =>
    exact fun _ role _ edge => by
      rw [role.2] at edge
      exact False.elim edge

/-- Table 7.
Says: the original class inclusion and equivalence laws still apply.
Does not say: all properties retain their old interpretations. -/
private theorem classAxioms : ClassAxioms (model d) where
  caxSco := fun le t => (EmptyModel.classAxioms d true).caxSco le t
  caxEqc1 := fun eq t => (EmptyModel.classAxioms d true).caxEqc1 eq t
  caxEqc2 := fun eq t => (EmptyModel.classAxioms d true).caxEqc2 eq t
  caxDw := fun h => False.elim h
  caxAdc := fun h => False.elim h

/-- Table 9.
Says: each restriction denotes top, so every required inclusion holds.
Does not say: the two restrictions have equivalent OWL meanings. -/
private theorem schema : Schema (model d) := by
  constructor <;> try exact fun h => False.elim h
  case scmCls => exact fun _ => ⟨.inl rfl,rfl,.inr (.inr rfl),.inr (.inl rfl)⟩
  case scmSco => exact fun a b => (EmptyModel.schema d true).scmSco a b
  case scmEqc1 => exact fun e => ⟨.inl e,.inl (Eq.symm e)⟩
  case scmEqc2 => exact fun a b => (EmptyModel.schema d true).scmEqc2 a b
  case scmDp => exact fun _ => ⟨rfl,rfl⟩
  case scmSpo => exact fun a b => Eq.trans a b
  case scmEqp1 => exact fun e => ⟨e,Eq.symm e⟩
  case scmEqp2 => exact fun e _ => e
  case scmSvf1 | scmSvf2 | scmAvf1 => exact fun _ _ b _ _ => .inr (.inr b)
  case scmAvf2 => exact fun a _ _ _ _ => .inr (.inr a)

/-- Rule model.
Says: the interpretation satisfies all of Tables 3–9.
Does not say: this is an OWL RDF-Based interpretation. -/
theorem rules : Rules d (model d) :=
  ⟨equality d,properties d,classes d,classAxioms d,datatypes d,schema d⟩

/-- Optional RDF axioms.
Says: the same interpretation satisfies every RDF axiomatic triple.
Does not say: the extra axioms follow from the rule theory alone. -/
theorem axioms : EmptyModel.withRdfAxioms (model d) := by
  intro s p o h
  rcases (mem_rdfAxioms s p o).mp h with row | ⟨_,rfl,rfl⟩
  · have shape : ∀ r ∈ rdfRows, r.2.1 = rdfType ∧
        (r.2.2 = RDFS.rdfProperty ∨ r.2.2 = RDFS.rdfList) := by decide
    have fixed : p = rdfType ∧ (o = RDFS.rdfProperty ∨ o = RDFS.rdfList) :=
      shape (s,p,o) row
    rcases fixed with ⟨rfl,rfl | rfl⟩ <;> exact trivial
  · exact trivial

variable {g : Graph2004}

/-- Graph satisfaction.
Says: one assignment works for every statement, under any allocation
of the blank nodes in the forward translation.
Does not say: RDF syntax identifies the three blank nodes. -/
theorem satisfies (m : Maps (restrictions dp).written g) : (model d).Satisfies g := by
  obtain ⟨_,n,rfl⟩ := m
  refine ⟨fun _ => .top,?_⟩
  rintro t (rfl | ⟨k,⟨ax,h,eq⟩,tr⟩)
  · exact trivial
  change ax ∈ (restrictions dp).axioms at h
  simp only [restrictions,input,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [row,Option.some.injEq] at eq; subst k
  all_goals first
    | cases tr; exact trivial
    | rcases tr with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact trivial
      · exact ⟨rfl,rfl⟩
      · rfl

/-- Consistency witness for the first-order theory.
Says: all these graphs admit a rule model with or without the extra
RDF axiomatic triples, for every choice of datatype specification.
Does not say: the structural ontology belongs to the RL profile. -/
theorem consistent (m : Maps (restrictions dp).written g) :
    FO.Consistent d g ∧ FO.Consistent d g EmptyModel.withRdfAxioms :=
  ⟨⟨Node A,model d,rules d,trivial,satisfies d m⟩,
   ⟨Node A,model d,rules d,axioms d,satisfies d m⟩⟩

/-- A single existential statement with its own blank-node scope. -/
def successor (b : BNodeId) : Graph2004 :=
  Graph2004.singleton ⟨.iri a,dp,.bnode b⟩

/-- Countermodel.
Says: membership in the existential restriction does not force a
dp successor by the RL/RDF rules, even with RDF axiomatic triples.
Does not say: the absence of such a successor follows from the rules. -/
theorem no_successor (m : Maps (restrictions dp).written g) (b : BNodeId) :
    ¬ Consequence d g (successor b) ∧
    ¬ Consequence d g (successor b) EmptyModel.withRdfAxioms := by
  have miss : ¬ (model d).Satisfies (successor b) := by
    rintro ⟨assign,all⟩
    exact empty d ((model d).iri a) (assign b) (all ⟨.iri a,dp,.bnode b⟩ rfl)
  exact ⟨fun ent => miss (ent (model d) (rules d) trivial (satisfies d m)),
    fun ent => miss (ent (model d) (rules d) (axioms d) (satisfies d m))⟩

#print axioms empty
#print axioms rules
#print axioms axioms
#print axioms satisfies
#print axioms consistent
#print axioms no_successor
end L4Factoidal.OWL.RL.FO.ForwardModel
