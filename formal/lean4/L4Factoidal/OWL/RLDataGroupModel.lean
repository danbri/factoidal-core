/-
OWL 2 Profiles §4.3, Tables 3–9 (2009 and 2012).
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules

A first-order model for New-Feature-DisjointDataProperties-002.
This proof client uses the transcribed graph names. The rules themselves
impose none of the following choices of carrier or interpretation.
-/
import L4Factoidal.OWL.RLConsistency
import L4Factoidal.OWL.RdfBased.DataGroupEntailmentTests

namespace L4Factoidal.OWL.RL.FO.DataGroupModel
open L4Factoidal.RDF Spec2004 RdfBased.Rdf2004
open RdfBased.DataGroupEntailment.DisjointDataProperties002
open RdfBased.VocabularyTables (owlOntology)
open EmptyModel (Node)

variable {A : Type} (d : Specification A)

/-- Keep the interpretation of all supported datatypes and the names
needed for the RDF axioms. Space 0 contains list cells, 1 the corresponding
properties, 2 their distinct sources and 3 the collection predicates.
Subproperty and equivalent property are both interpreted by identity. -/
def iri (u : WfIri) : Node A :=
  match EmptyModel.name true u with
  | .bottom =>
    if u = rdfFirst then .symbol 3 0
    else if u = rdfRest then .symbol 3 1
    else if u = owlMembers then .symbol 3 2
    else if u = rdfNil then .symbol 0 0
    else if u ∈ [rdfsSubPropertyOf,owlEquivalentProperty] then .same
    else if u ∈ [owlOntology,owlAllDisjointProperties,owlDatatypeProperty] then .top
    else if u = name then .symbol 1 2
    else if u = address then .symbol 1 1
    else if u = zip then .symbol 1 0
    else if u = peter then .symbol 2 2
    else if u = griffin then .symbol 2 1
    else if u = petre then .symbol 2 0
    else .bottom
  | other => other

/-- Table 8 requires owl:differentFrom on distinct data values. Its
extension in this interpretation contains only these pairs. -/
def relation (x p y : Node A) : Prop :=
  match p with
  | .different => ∃ u v, x = .value u ∧ y = .value v ∧ u ≠ v
  | .symbol 3 0 => ∃ j, x = .symbol 0 (j+1) ∧ y = .symbol 1 j
  | .symbol 3 1 => ∃ j, x = .symbol 0 (j+1) ∧ y = .symbol 0 j
  | .symbol 3 2 => True
  | .symbol 1 j => x = .symbol 2 j
  | _ => EmptyModel.relation d x p y

def model : Model (Node A) :=
  { EmptyModel.model d true with iri := iri, T := relation d }

private theorem equality : Equality (model d) where
  eqRef := fun _ => ⟨rfl,rfl,rfl⟩
  eqSym := fun h => Eq.symm h
  eqTrans := fun a b => Eq.trans a b
  eqRepS := fun {x y _ _} eq h => (show x = y from eq) ▸ h
  eqRepP := fun {p q _ _} eq h => (show p = q from eq) ▸ h
  eqRepO := fun {x y _ _} eq h => (show x = y from eq) ▸ h
  eqDiff1 := by
    intro x y h diff
    obtain ⟨a,b,rfl,rfl,ne⟩ := diff
    exact ne (Node.value.inj h)
  eqDiff2 := fun h => False.elim h
  eqDiff3 := fun h => False.elim h

private theorem literal {l : LiteralName} {v : A} (ok : Value d l v) :
    (model d).literal l = .value v := by
  cases l <;> exact EmptyModel.literal d true ok

private theorem datatype {u : WfIri} (ok : Supported u) :
    (model d).iri u = .datatype u := by
  change iri u = _
  unfold iri
  rw [show (EmptyModel.name true u : Node A) = .datatype u from EmptyModel.datatype d true ok]

private theorem datatypes : Datatypes d (model d) where
  dtType1 := fun _ => trivial
  dtType2 := fun val ok mem => by
    rw [literal d val,datatype d ok]
    exact (EmptyModel.type_value d true).mpr mem
  dtEq := fun left right => (literal d left).trans (literal d right).symm
  dtDiff := fun left right ne => ⟨_,_,literal d left,literal d right,ne⟩
  dtNotType := fun val ok no edge => by
    rw [literal d val,datatype d ok] at edge
    exact no ((EmptyModel.type_value d true).mp edge)

/-- Along any reading of any cell, the property indices strictly
decrease. This proves disjointness for all pairs, including positions
separated by one or more intervening members. -/
private theorem indices {h : Node A} {ps} (seq : (model d).LIST h ps) :
    ∃ n, h = .symbol 0 n ∧ (∀ p ∈ ps, ∃ i, p = .symbol 1 i ∧ i < n) ∧ ps.Nodup := by
  induction seq with
  | single first _ =>
    obtain ⟨j,rfl,rfl⟩ := first
    exact ⟨j+1,rfl,by simp,by simp⟩
  | @cons h a z ps first rest _ ih =>
    obtain ⟨j,rfl,rfl⟩ := first
    obtain ⟨k,e,rfl⟩ := rest
    obtain ⟨n,f,less,nd⟩ := ih
    cases e
    cases f
    refine ⟨j+1,rfl,?_,List.nodup_cons.mpr ⟨?_,nd⟩⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | mem
      · exact ⟨j,rfl,Nat.lt_succ_self j⟩
      · obtain ⟨i,eq,lt⟩ := less p mem
        exact ⟨i,eq,Nat.lt_succ_of_lt lt⟩
    · intro hit
      obtain ⟨i,eq,lt⟩ := less _ hit
      cases eq
      exact Nat.lt_irrefl _ lt

private theorem distinct {p q : Node A} {ps : List (Node A)}
    (pair : Earlier p q ps) (nd : ps.Nodup) : p ≠ q := by
  induction pair with
  | first mem => exact fun eq => (List.nodup_cons.mp nd).1 (eq.symm ▸ mem)
  | skip _ ih => exact ih (List.nodup_cons.mp nd).2

private theorem properties : Properties (model d) where
  prpAp := fun _ => trivial
  prpDom := fun h => False.elim h
  prpRng := fun h => False.elim h
  prpFp := fun h => False.elim h
  prpIfp := fun h => False.elim h
  prpIrp := fun h => False.elim h
  prpSymp := fun h => False.elim h
  prpAsyp := fun h => False.elim h
  prpTrp := fun h => False.elim h
  prpSpo1 := fun {p q _ _} eq h => (show p = q from eq) ▸ h
  prpSpo2 := fun h => False.elim h
  prpEqp1 := fun {p q _ _} eq h => (show p = q from eq) ▸ h
  prpEqp2 := fun {p q _ _} eq h => (show q = p from Eq.symm eq) ▸ h
  prpPdw := fun h => False.elim h
  prpAdp := by
    intro _ _ _ p q u _ _ _ seq pair left right
    obtain ⟨_,_,members,nd⟩ := indices d seq
    obtain ⟨i,rfl,_⟩ := members p pair.members.1
    obtain ⟨j,rfl,_⟩ := members q pair.members.2
    have eq : (Node.symbol 2 i : Node A) = .symbol 2 j :=
      (show u = .symbol 2 i from left).symm.trans right
    cases eq
    exact distinct pair nd rfl
  prpInv1 := fun h => False.elim h
  prpInv2 := fun h => False.elim h
  prpKey := fun h => False.elim h
  prpNpa1 := fun h => False.elim h
  prpNpa2 := fun h => False.elim h

private theorem classes : Classes (model d) where
  clsThing := trivial
  clsNothing1 := trivial
  clsNothing2 := fun h => h
  clsInt1 := fun h => False.elim h
  clsInt2 := fun h => False.elim h
  clsUni := fun h => False.elim h
  clsCom := fun h => False.elim h
  clsSvf1 := fun h => False.elim h
  clsSvf2 := fun h => False.elim h
  clsAvf := fun h => False.elim h
  clsHv1 := fun h => False.elim h
  clsHv2 := fun h => False.elim h
  clsMaxc1 := fun h => False.elim h
  clsMaxc2 := fun h => False.elim h
  clsMaxqc1 := fun h => False.elim h
  clsMaxqc2 := fun h => False.elim h
  clsMaxqc3 := fun h => False.elim h
  clsMaxqc4 := fun h => False.elim h
  clsOo := fun h => False.elim h

private theorem classAxioms : ClassAxioms (model d) where
  caxSco := fun le t => (EmptyModel.classAxioms d true).caxSco le t
  caxEqc1 := fun {a b _} eq t => (show a = b from eq) ▸ t
  caxEqc2 := fun {a b _} eq t => (show b = a from Eq.symm eq) ▸ t
  caxDw := fun h => False.elim h
  caxAdc := fun h => False.elim h

private theorem schema : Schema (model d) where
  scmCls := fun _ => ⟨.inl rfl,rfl,.inr (.inr rfl),.inr (.inl rfl)⟩
  scmSco := fun a b => (EmptyModel.schema d true).scmSco a b
  scmEqc1 := fun e => ⟨.inl e,.inl (Eq.symm e)⟩
  scmEqc2 := fun a b => (EmptyModel.schema d true).scmEqc2 a b
  scmOp := fun h => False.elim h
  scmDp := fun _ => ⟨rfl,rfl⟩
  scmSpo := fun a b => Eq.trans a b
  scmEqp1 := fun e => ⟨e,Eq.symm e⟩
  scmEqp2 := fun e _ => e
  scmDom1 := fun h => False.elim h
  scmDom2 := fun h => False.elim h
  scmRng1 := fun h => False.elim h
  scmRng2 := fun h => False.elim h
  scmHv := fun h => False.elim h
  scmSvf1 := fun h => False.elim h
  scmSvf2 := fun h => False.elim h
  scmAvf1 := fun h => False.elim h
  scmAvf2 := fun h => False.elim h
  scmInt := fun h => False.elim h
  scmUni := fun h => False.elim h

theorem rules : Rules d (model d) :=
  ⟨equality d,properties d,classes d,classAxioms d,datatypes d,schema d⟩

/-- Every RDF axiomatic triple, including the entire rdf:_n family,
has a type object interpreted by the universal class in this model. -/
theorem axioms : EmptyModel.withRdfAxioms (model d) := by
  intro s p o h
  rcases (mem_rdfAxioms s p o).mp h with row | ⟨_,rfl,rfl⟩
  · have shape : ∀ r ∈ rdfRows, r.2.1 = rdfType ∧
        (r.2.2 = RDFS.rdfProperty ∨ r.2.2 = RDFS.rdfList) := by decide
    have fixed : p = rdfType ∧ (o = RDFS.rdfProperty ∨ o = RDFS.rdfList) :=
      shape (s,p,o) row
    rcases fixed with ⟨rfl,rfl | rfl⟩ <;> exact trivial
  · exact trivial

#print axioms rules
#print axioms axioms
end L4Factoidal.OWL.RL.FO.DataGroupModel
