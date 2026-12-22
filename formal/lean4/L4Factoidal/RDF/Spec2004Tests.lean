/-
RDF Semantics (10 February 2004), §§1.4–1.5, 3.1 and 4.1.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

A two-element RDFS interpretation separating vocabulary coverage
from truth of the totalised triples, and separate assignments from
a single assignment for the union of graphs.
-/
import L4Factoidal.RDF.Spec2004

namespace L4Factoidal.RDF.Spec2004.ModelTests
open L4Factoidal.RDFS

/-- Exactly rdfV and rdfsV, including the infinite membership family.
There are no literal occurrences to constrain the XML map. -/
private def vocab : Vocabulary where
  iri u := rdfVocabulary u ∨ rdfsVocabulary u
  plain _ := False
  typed _ := False

/-- The two property extensions are the Boolean order and the full
relation. Their inclusion order is itself the Boolean order. -/
private def den (p : WfIri) : Bool := p != rdfsSubPropertyOf
private def edge (p x y : Bool) : Prop := p = true ∨ x = y ∨ y = true

private def model : Interp where
  idom := Bool
  idomWit := false
  iIri := den
  iLit _ := false
  iTt _ _ _ := false
  iext := edge

private def values : Assignment model where
  plain _ := false
  typed _ := false

private def row (r : WfIri × WfIri × WfIri) :=
  edge (den r.2.1) (den r.1) (den r.2.2)

private theorem rdfRowsHold : GraphDen.Satisfies model rdfAxioms := by
  have fixed : ∀ r ∈ rdfRows, row r := by unfold row edge; decide +kernel
  refine ⟨fun _ => false,?_⟩
  intro t mem
  obtain ⟨s,p,o,rfl,_⟩ := rdfAxioms_over mem
  rcases (mem_rdfAxioms s p o).mp mem with h | ⟨_,rfl,rfl⟩
  · exact fixed _ h
  · exact Or.inl rfl

private theorem rdfsRowsHold : GraphDen.Satisfies model rdfsAxioms := by
  have fixed : ∀ r ∈ rdfsRows, row r := by unfold row edge; decide +kernel
  refine ⟨fun _ => false,?_⟩
  intro t mem
  obtain ⟨s,p,o,rfl,_⟩ := rdfsAxioms_over mem
  rcases (mem_rdfsAxioms s p o).mp mem with h | ⟨_,h⟩
  · exact fixed _ h
  · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact Or.inl rfl

private theorem trans (p q r : Bool) (a : edge false p q) (b : edge false q r) :
    edge false p r := by
  rcases b with impossible | rfl | h
  · contradiction
  · exact a
  · exact .inr (.inr h)

private theorem inclusion (p q : Bool) (h : edge false p q) (x y : Bool) (e : edge p x y) :
    edge q x y := by
  rcases h with impossible | rfl | top
  · contradiction
  · exact e
  · exact .inl top

/-- Every resource is a class and a property. Class extensions and
the extension of rdfs:Literal contain both elements. -/
theorem witness (xml : String → Option model.idom) : Rdfs vocab values xml where
  names _ h := .inl h
  properties _ _ _ _ := Or.inl rfl
  plain _ h := h.elim
  distinct _ _ h := h.elim
  xmlInjective _ _ _ h := h.elim
  xmlNotString _ _ _ h := h.elim
  wellTyped _ h := h.elim
  illTyped _ h := h.elim
  axioms := rdfRowsHold
  schemaNames _ h := .inr h
  schemaAxioms := rdfsRowsHold
  resource _ := Or.inl rfl
  domain _ _ _ _ _ _ := Or.inl rfl
  range _ _ _ _ _ _ := Or.inl rfl
  subPropRefl _ _ := Or.inr (.inl rfl)
  subPropTrans := trans
  subProp p q h := ⟨Or.inl rfl,Or.inl rfl,inclusion p q h⟩
  classResource _ _ := Or.inl rfl
  subClassRefl _ _ := Or.inl rfl
  subClassTrans _ _ _ _ _ := Or.inl rfl
  subClass _ _ _ := ⟨Or.inl rfl,Or.inl rfl,fun _ _ => Or.inl rfl⟩
  member _ _ := Or.inr (.inr rfl)
  literal _ _ := Or.inl rfl

private def missing : WfIri := ⟨"urn:outside",rfl⟩
private def outsidePredicate : Statement := ⟨.iri rdfType,missing,.iri rdfType⟩
private def outsideObject : Statement := ⟨.iri rdfType,rdfType,.iri missing⟩
private def outsideLiteral : Statement := ⟨.iri rdfType,rdfType,.plain ⟨"word",none⟩⟩

private theorem absent : ¬ vocab.iri missing := by
  change ¬ ((missing ∈ rdfNames ∨ IsRdfMemberIri missing) ∨ missing ∈ rdfsNames)
  rw [← memberDigits_isSome_iff]
  decide +kernel

/-- Totalising IS and IL supplies a value for everything. Even a true
property edge cannot make a graph with a missing name true in V. -/
theorem scope_gap :
    (∀ a, Holds values a outsidePredicate ∧ Holds values a outsideObject ∧
      Holds values a outsideLiteral) ∧
    ¬ Satisfies vocab values (Graph2004.singleton outsidePredicate) ∧
    ¬ Satisfies vocab values (Graph2004.singleton outsideObject) ∧
    ¬ Satisfies vocab values (Graph2004.singleton outsideLiteral) :=
  ⟨fun _ => ⟨⟨Or.inl rfl,Or.inl rfl⟩,⟨Or.inl rfl,Or.inl rfl⟩,⟨Or.inl rfl,Or.inl rfl⟩⟩,
    fun h => absent (h.1 _ rfl).2.1,
    fun h => absent (h.1 _ rfl).2.2,
    fun h => (h.1 _ rfl).2.2⟩

/-- Even agreement of all denotations leaves a genuine coverage
condition in Rdf.satisfies_project. -/
theorem projection_needs_scope :
    ∃ ok : (Graph2004.singleton outsideLiteral).Projectable,
      Compatible values (Graph2004.singleton outsideLiteral) ok ∧
      GraphDen.Satisfies model ((Graph2004.singleton outsideLiteral).project ok) ∧
      ¬ Satisfies vocab values (Graph2004.singleton outsideLiteral) := by
  have ok : (Graph2004.singleton outsideLiteral).Projectable := by
    rintro t (h : t = outsideLiteral)
    subst t
    exact True.intro
  refine ⟨ok,?_,⟨fun _ => false,?_⟩,scope_gap.2.2.2⟩
  · rintro _ t (h : t = outsideLiteral)
    subst t
    rfl
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := Graph2004.mem_project_iff.mp ht
    have eq : s = outsideLiteral := hs
    subst s
    exact Or.inl rfl

private def lower (b : BNodeId) : Statement :=
  ⟨.bnode b,rdfsSubPropertyOf,.iri rdfsSubPropertyOf⟩
private def upper (b : BNodeId) : Statement :=
  ⟨.iri rdfType,rdfsSubPropertyOf,.bnode b⟩

private theorem subName : vocab.iri rdfsSubPropertyOf :=
  Or.inr (by unfold rdfsVocabulary; decide +kernel)

private theorem lowerSat (b : BNodeId) :
    Satisfies vocab values (Graph2004.singleton (lower b)) := by
  refine ⟨(Vocabulary.covers_singleton _).mpr ⟨True.intro,subName,subName⟩,fun _ => false,?_⟩
  rintro t (h : t = lower b)
  subst t
  exact ⟨Or.inl rfl,Or.inr (.inl rfl)⟩

private theorem upperSat (b : BNodeId) :
    Satisfies vocab values (Graph2004.singleton (upper b)) := by
  have tn : vocab.iri rdfType := .inl (.inl (List.mem_cons_self ..))
  refine ⟨(Vocabulary.covers_singleton _).mpr ⟨tn,subName,True.intro⟩,fun _ => true,?_⟩
  rintro t (h : t = upper b)
  subst t
  exact ⟨Or.inl rfl,Or.inr (.inr rfl)⟩

/-- Separately the graphs can assign b to the bottom and top points.
Within the union one assignment must meet both requirements. -/
theorem shared_label (b : BNodeId) :
    Satisfies vocab values (Graph2004.singleton (lower b)) ∧
    Satisfies vocab values (Graph2004.singleton (upper b)) ∧
    ¬ Satisfies vocab values ((Graph2004.singleton (lower b)).union
      (Graph2004.singleton (upper b))) := by
  refine ⟨lowerSat b,upperSat b,?_⟩
  intro both
  obtain ⟨_,_,a,h,k⟩ := satisfies_union.mp both
  have lo : edge false (a b) false := (h _ rfl).2
  have hi : edge false true (a b) := (k _ rfl).2
  exact (by simp [edge] : ¬ edge false true false) (trans _ _ _ hi lo)

/-- Standardising the two labels apart restores satisfiability. -/
theorem distinct_labels (b c : BNodeId) (ne : c ≠ b) :
    Satisfies vocab values ((Graph2004.singleton (lower b)).union
      (Graph2004.singleton (upper c))) := by
  apply satisfies_union.mpr
  refine ⟨(lowerSat b).1,(upperSat c).1,fun i => i != b,?_,?_⟩
  · rintro t (h : t = lower b)
    subst t
    exact ⟨Or.inl rfl,Or.inr (.inl (by change (b != b) = false; simp))⟩
  · rintro t (h : t = upper c)
    subst t
    exact ⟨Or.inl rfl,Or.inr (.inr (by change (c != b) = true; simpa using ne))⟩

#print axioms witness
#print axioms scope_gap
#print axioms projection_needs_scope
#print axioms shared_label
#print axioms distinct_labels

end L4Factoidal.RDF.Spec2004.ModelTests
