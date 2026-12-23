/-
OWL 2 Profiles §4.3, Tables 3–9 (2009 and 2012).
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules

A model of the published first-order theory for the empty RDF graph,
at every supplied datatype specification. The theory omits the RDF
axiomatic triples. One of those triples separates the two theories.
-/
import L4Factoidal.OWL.RLConsequence

namespace L4Factoidal.OWL.RL.FO.EmptyModel
open L4Factoidal.RDF Spec2004 RdfBased.Rdf2004

/-- Keep different data values separate. Each supported datatype
has its own node, so overlapping value spaces cause no identifications. -/
inductive Node (A : Type) where
  | value (v : A)
  | datatype (u : WfIri)
  /-- Further resources for extensions of this example interpretation. -/
  | symbol (space index : Nat)
  | top | bottom
  | typeOf | subClass | same | different

variable {A : Type} (d : Specification A) (rdf : Bool)

/-- The first-order theory has no unique name assumption. In this
model the universal class also serves as the class of classes, the
class of datatypes and the class of annotation properties. Other
unused predicates denote the empty relation at bottom. The switch
changes only the names rdf:Property and rdf:List, the only objects
of the RDF axiomatic triples. -/
def name (u : WfIri) : Node A :=
  if u.val ∈ Profiles.rlDatatypes then .datatype u
  else if u = rdfType then .typeOf
  else if u = rdfsSubClassOf then .subClass
  else if u = owlSameAs ∨ u = owlEquivalentClass then .same
  else if u = owlDifferentFrom then .different
  else if u ∈ [owlThing,owlClass,rdfsDatatype,owlAnnotationProperty] then .top
  else if u ∈ [RDFS.rdfProperty,RDFS.rdfList] then (if rdf then .top else .bottom)
  else .bottom

def Sub (x y : Node A) : Prop := x = y ∨ x = .bottom ∨ y = .top

def HasType (x : Node A) : Node A → Prop
  | .top => True
  | .datatype u => ∃ v, x = .value v ∧ Contains d u v
  | _ => False

/-- The only four predicates with nonempty extensions. Equality
is identity in this particular model. -/
def relation (x p y : Node A) : Prop :=
  match p with
  | .typeOf => HasType d x y
  | .subClass => Sub x y
  | .same => x = y
  | .different => x ≠ y
  | _ => False

def model : Model (Node A) where
  iri := name rdf
  plain l := .value (d.data.plain l)
  typed l :=
    match (d.data.entry l.datatype).bind (fun k => d.data.lexical k l.text) with
    | some v => .value v
    | none => .bottom
  T := relation d

theorem distinct : (model d rdf).iri owlThing ≠ (model d rdf).iri owlNothing := by
  change (Node.top : Node A) ≠ .bottom
  nofun

theorem literal {l : LiteralName} {v : A} (ok : Value d l v) :
    (model d rdf).literal l = .value v := by
  cases l with
  | plain a => exact congrArg Node.value ok.2
  | typed a =>
    obtain ⟨k,entry,lex⟩ := ok.2
    simp [Model.literal,model,entry,lex]

theorem datatype {u : WfIri} (ok : Supported u) : (model d rdf).iri u = .datatype u := by
  change (name rdf u : Node A) = .datatype u
  unfold name
  rw [if_pos (show u.val ∈ Profiles.rlDatatypes from ok)]

theorem type_value {v : A} {u : WfIri} :
    (model d rdf).T (.value v) ((model d rdf).iri rdfType) (.datatype u) ↔ Contains d u v := by
  change (∃ w, Node.value v = .value w ∧ Contains d u w) ↔ _
  simp

/-- Tables 4 and 8. Distinctness and equality are evaluated on the
common carrier, including across the plain and typed literal forms. -/
theorem equality : Equality (model d rdf) where
  eqRef := fun _ => ⟨rfl,rfl,rfl⟩
  eqSym := fun h => Eq.symm h
  eqTrans := fun a b => Eq.trans a b
  eqRepS := fun {x y _ _} eq h => (show x = y from eq) ▸ h
  eqRepP := fun {p q _ _} eq h => (show p = q from eq) ▸ h
  eqRepO := fun {x y _ _} eq h => (show x = y from eq) ▸ h
  eqDiff1 := fun {x y} eq diff => (show x ≠ y from diff) eq
  eqDiff2 := fun h => False.elim h
  eqDiff3 := fun h => False.elim h

theorem datatypes : Datatypes d (model d rdf) where
  dtType1 := fun _ => trivial
  dtType2 := fun val ok mem => by
    rw [literal d rdf val,datatype d rdf ok]
    exact (type_value d rdf).mpr mem
  dtEq := fun left right => (literal d rdf left).trans (literal d rdf right).symm
  dtDiff := fun left right ne => by
    rw [literal d rdf left,literal d rdf right]
    exact fun eq => ne (Node.value.inj eq)
  dtNotType := fun val ok no edge => by
    rw [literal d rdf val,datatype d rdf ok] at edge
    exact no ((type_value d rdf).mp edge)

/-- Table 5. Annotation properties have the universal type. No
property characteristic, property axiom or assertion frame is present. -/
theorem properties : Properties (model d rdf) where
  prpAp := fun _ => trivial
  prpDom := fun h => False.elim h
  prpRng := fun h => False.elim h
  prpFp := fun h => False.elim h
  prpIfp := fun h => False.elim h
  prpIrp := fun h => False.elim h
  prpSymp := fun h => False.elim h
  prpAsyp := fun h => False.elim h
  prpTrp := fun h => False.elim h
  prpSpo1 := fun h => False.elim h
  prpSpo2 := fun h => False.elim h
  prpEqp1 := fun h => False.elim h
  prpEqp2 := fun h => False.elim h
  prpPdw := fun h => False.elim h
  prpAdp := fun h => False.elim h
  prpInv1 := fun h => False.elim h
  prpInv2 := fun h => False.elim h
  prpKey := fun h => False.elim h
  prpNpa1 := fun h => False.elim h
  prpNpa2 := fun h => False.elim h

/-- Table 6. Nothing is a class and has no instances. -/
theorem classes : Classes (model d rdf) where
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

private theorem inherits {x a b : Node A} (le : Sub a b) (member : HasType d x a) :
    HasType d x b := by
  rcases le with rfl | rfl | rfl
  · exact member
  · exact False.elim member
  · exact trivial

/-- Table 7. The subclass relation transfers membership upward. -/
theorem classAxioms : ClassAxioms (model d rdf) where
  caxSco := fun le t => inherits d le t
  caxEqc1 := fun {a b _} eq t => (show a = b from eq) ▸ t
  caxEqc2 := fun {a b _} eq t => (show b = a from Eq.symm eq) ▸ t
  caxDw := fun h => False.elim h
  caxAdc := fun h => False.elim h

private theorem transitive {x y z : Node A} (xy : Sub x y) (yz : Sub y z) : Sub x z := by
  rcases xy with rfl | rfl | rfl
  · exact yz
  · exact .inr (.inl rfl)
  · rcases yz with rfl | h | h
    · exact .inr (.inr rfl)
    · contradiction
    · exact .inr (.inr h)

private theorem antisymmetric {x y : Node A} (xy : Sub x y) (yx : Sub y x) : x = y := by
  rcases xy with eq | rfl | rfl
  · exact eq
  · rcases yx with eq | eq | bad
    · exact eq.symm
    · exact eq.symm
    · contradiction
  · rcases yx with eq | bad | eq
    · exact eq.symm
    · contradiction
    · exact eq

/-- Table 9. Every class is below the top and above the bottom.
The two-way inclusions are exactly the diagonal. -/
theorem schema : Schema (model d rdf) where
  scmCls := fun _ => ⟨.inl rfl,rfl,.inr (.inr rfl),.inr (.inl rfl)⟩
  scmSco := fun a b => transitive a b
  scmEqc1 := fun e => ⟨.inl e,.inl (Eq.symm e)⟩
  scmEqc2 := fun a b => antisymmetric a b
  scmOp := fun h => False.elim h
  scmDp := fun h => False.elim h
  scmSpo := fun h => False.elim h
  scmEqp1 := fun h => False.elim h
  scmEqp2 := fun h => False.elim h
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

theorem rules : Rules d (model d rdf) :=
  ⟨equality d rdf,properties d rdf,classes d rdf,classAxioms d rdf,datatypes d rdf,schema d rdf⟩

def empty : Graph2004 := fun _ => False

theorem satisfies : (model d rdf).Satisfies empty :=
  ⟨fun _ => .bottom,fun _ h => False.elim h⟩

theorem consistent : FO.Consistent d empty :=
  ⟨Node A,model d false,rules d false,trivial,satisfies d false⟩

/-- The RDF axiomatic triple about rdf:type in RDF Semantics §3.1.
OWL 2 Profiles explicitly permits implementations to include these
axiomatic triples as additional rules after Table 9. -/
def rdfAxiom : Graph2004 :=
  Graph2004.singleton ⟨.iri rdfType,rdfType,.iri RDFS.rdfProperty⟩

theorem not_consequence : ¬ Consequence d empty rdfAxiom := by
  intro ent
  obtain ⟨_,all⟩ := ent (model d false) (rules d false) trivial (satisfies d false)
  exact all ⟨.iri rdfType,rdfType,.iri RDFS.rdfProperty⟩ rfl

/-- Require all RDF 2004 §3.1 axiomatic triples, including the infinite
rdf:_n family. They contain only URI references (rdfAxioms_over). -/
def withRdfAxioms : Extra := fun m => ∀ s p o, ⟨.iri s,p,.iri o⟩ ∈ rdfAxioms →
  m.T (m.iri s) (m.iri p) (m.iri o)

theorem rdfAxioms_hold : withRdfAxioms (model d true) := by
  intro s p o h
  rcases (mem_rdfAxioms s p o).mp h with row | ⟨_,rfl,rfl⟩
  · have shape : ∀ r ∈ rdfRows, r.2.1 = rdfType ∧
        (r.2.2 = RDFS.rdfProperty ∨ r.2.2 = RDFS.rdfList) := by decide
    have fixed : p = rdfType ∧ (o = RDFS.rdfProperty ∨ o = RDFS.rdfList) :=
      shape (s,p,o) row
    rcases fixed with ⟨rfl,rfl | rfl⟩ <;> exact trivial
  · exact trivial

theorem extended_consistent : FO.Consistent d empty withRdfAxioms :=
  ⟨Node A,model d true,rules d true,rdfAxioms_hold d,satisfies d true⟩

theorem extended_consequence : Consequence d empty rdfAxiom withRdfAxioms := by
  intro D m _ ax _
  refine ⟨fun _ => m.iri rdfType,?_⟩
  intro t ht
  change t = ⟨.iri rdfType,rdfType,.iri RDFS.rdfProperty⟩ at ht
  subst t
  exact ax rdfType rdfType RDFS.rdfProperty ((mem_rdfAxioms ..).mpr (.inl (by decide)))

#print axioms distinct
#print axioms literal
#print axioms datatype
#print axioms type_value
#print axioms rules
#print axioms consistent
#print axioms not_consequence
#print axioms extended_consistent
#print axioms extended_consequence
end L4Factoidal.OWL.RL.FO.EmptyModel
