import L4Factoidal.OWL.RdfBased.BooleanTables

/-! Proof controls for Tables 5.4 and 5.5. The concrete reduct below
witnesses these tables alone. No assumption is made here about the
remaining tables or the validity of a particular RDF serialisation. -/
namespace L4Factoidal.OWL.RdfBased.BooleanTablesTests
open L4Factoidal.RDF L4Factoidal.OWL.RL BooleanTables

section
variable {i : Interp} (h : BooleanTables i)
    {z s c d x : i.idom} {xs : List i.idom}
include h

-- The class rows give both the extension and typing of every operand.
theorem union_operand (seq : SeqIs i s xs) (mem : c ∈ xs)
    (edge : i.iext (i.iIri owlUnionOf) z s) :
    icext i c (i.iIri RDFS.rdfsClass) ∧ (icext i x c → icext i x z) := by
  obtain ⟨_,typed,ext⟩ := (h.unionOf z s xs seq).mp edge
  exact ⟨typed c mem, fun hx => (ext x).mpr ⟨c,mem,hx⟩⟩

theorem intersection_operand (seq : SeqIs i s xs) (mem : c ∈ xs)
    (edge : i.iext (i.iIri owlIntersectionOf) z s) :
    icext i c (i.iIri RDFS.rdfsClass) ∧ (icext i x z → icext i x c) :=
  ⟨((h.intersectionOf z s xs seq).mp edge).2.1 c mem,
    fun hx => h.condIntersectionOf z s xs x edge seq hx c mem⟩

-- The reverse directions recognise duplicate operands and values.
theorem repeated_class (seq : SeqIs i s [c,c]) (typed : icext i c (i.iIri RDFS.rdfsClass)) :
    i.iext (i.iIri owlUnionOf) c s ∧ i.iext (i.iIri owlIntersectionOf) c s := by
  rw [h.unionOf c s _ seq,h.intersectionOf c s _ seq]
  simp [typed]

theorem repeated_value (seq : SeqIs i s [x,x]) (typed : icext i z (i.iIri RDFS.rdfsClass))
    (only : ∀ y, icext i y z ↔ y = x) (value : icext i x (i.iIri RDFS.rdfsLiteral)) :
    i.iext (i.iIri owlOneOf) z s ∧ icext i z (i.iIri RDFS.rdfsDatatype) := by
  have edge := (h.oneOf z s _ seq).mpr ⟨typed,by simpa using only⟩
  exact ⟨edge,h.datatypeOneOf z s _ seq (by simp) (by simp [value]) edge⟩

theorem datatype_connectives (seq : SeqIs i s [c,d])
    (hc : icext i c (i.iIri RDFS.rdfsDatatype)) (hd : icext i d (i.iIri RDFS.rdfsDatatype))
    (edge : i.iext (i.iIri owlUnionOf) z s ∨ i.iext (i.iIri owlIntersectionOf) z s) :
    icext i z (i.iIri RDFS.rdfsDatatype) := by
  have all : ∀ a ∈ [c,d], icext i a (i.iIri RDFS.rdfsDatatype) := by simp [hc,hd]
  exact edge.elim (h.datatypeUnion z s _ seq (by simp) all)
    (h.datatypeIntersection z s _ seq (by simp) all)

theorem incompatible_readings (empty : SeqIs i s []) (other : SeqIs i s (x :: xs)) :
    ¬ i.iext (i.iIri owlOneOf) z s := by
  intro edge
  exact List.not_mem_nil ((h.enumeration_ext edge empty other x).mpr (by simp))

end

-- This reduct has no rdf:first edges. Only the empty reading exists.
-- Two classes have the universal and empty extensions. LV is a proper
-- nonempty subset of IR, and IDC is empty.
private def member (x c : WfIri) : Prop :=
  c = owlThing ∨ (c = RDFS.rdfsClass ∧ (x = owlThing ∨ x = owlNothing)) ∨
    (c = RDFS.rdfsLiteral ∧ x = rdfNil)

private def relation (p z s : WfIri) : Prop :=
  if p = RDFS.rdfType then member z s
  else if p = owlIntersectionOf then
    s = rdfNil ∧ member z RDFS.rdfsClass ∧ ∀ x, member x z
  else if p = owlUnionOf ∨ p = owlOneOf then
    s = rdfNil ∧ member z RDFS.rdfsClass ∧ ∀ x, ¬ member x z
  else if p = owlComplementOf then
    member z RDFS.rdfsClass ∧ member s RDFS.rdfsClass ∧ ∀ x, member x z ↔ ¬ member x s
  else if p = VocabularyTables.owlDatatypeComplementOf then z = RDFS.rdfsLiteral ∧ s = owlNothing
  else False

private def sample : Interp where
  idom := WfIri
  idomWit := rdfNil
  iIri := id
  iLit _ := rdfNil
  iTt _ _ _ := rdfNil
  iext := relation

private theorem only_nil {s : sample.idom} {xs : List sample.idom} (seq : SeqIs sample s xs) :
    s = rdfNil ∧ xs = [] := by
  cases xs with
  | nil => exact ⟨seq,rfl⟩
  | cons x xs =>
    obtain ⟨_,first,_⟩ := seq
    change relation rdfFirst s x at first
    simp +decide [relation] at first

theorem sample_meets : BooleanTables sample where
  intersectionOf := by
    intro z s cs seq
    obtain ⟨rfl,rfl⟩ := only_nil seq
    simp
    simp +decide [icext,sample,relation]
  datatypeIntersection := by
    intro z s ds seq nonempty
    exact (nonempty (only_nil seq).2).elim
  unionOf := by
    intro z s cs seq
    obtain ⟨rfl,rfl⟩ := only_nil seq
    simp
    simp +decide [icext,sample,relation]
  datatypeUnion := by
    intro z s ds seq nonempty
    exact (nonempty (only_nil seq).2).elim
  complementOf := by
    intro z c
    simp +decide [icext,sample,relation]
  datatypeComplementOf := by
    intro z d edge x
    change relation VocabularyTables.owlDatatypeComplementOf z d at edge
    simp +decide [relation] at edge
    obtain ⟨rfl,rfl⟩ := edge
    simp +decide [icext,sample,relation,member]
  oneOf := by
    intro z s es seq
    obtain ⟨rfl,rfl⟩ := only_nil seq
    simp
    simp +decide [icext,sample,relation]
  datatypeOneOf := by
    intro z s vs seq nonempty
    exact (nonempty (only_nil seq).2).elim

-- The empty sequence licenses the class constructs without forcing
-- datatype membership by vacuity.
theorem nil_without_datatypes :
    sample.iext owlIntersectionOf owlThing rdfNil ∧
    sample.iext owlUnionOf owlNothing rdfNil ∧ sample.iext owlOneOf owlNothing rdfNil ∧
    ¬ icext sample owlThing RDFS.rdfsDatatype ∧ ¬ icext sample owlNothing RDFS.rdfsDatatype := by
  simp +decide [icext,sample,relation,member]

-- The datatype complement of the empty class here is LV. The
-- ordinary complement is IR, which also contains owl:Thing.
theorem different_universes :
    sample.iext VocabularyTables.owlDatatypeComplementOf RDFS.rdfsLiteral owlNothing ∧
    sample.iext owlComplementOf owlThing owlNothing ∧
    icext sample rdfNil RDFS.rdfsLiteral ∧ ¬ icext sample owlThing RDFS.rdfsLiteral ∧
    icext sample owlThing owlThing := by
  simp +decide [icext,sample,relation,member]

-- Equality with the relative complement need not produce an edge.
theorem no_datatype_converse :
    (∀ x, icext sample x owlNothing ↔
      icext sample x RDFS.rdfsLiteral ∧ ¬ icext sample x owlThing) ∧
    ¬ sample.iext VocabularyTables.owlDatatypeComplementOf owlNothing owlThing := by
  simp +decide [icext,sample,relation,member]

#print axioms sample_meets
#print axioms nil_without_datatypes
#print axioms different_universes
#print axioms no_datatype_converse
#print axioms repeated_class
#print axioms repeated_value
#print axioms incompatible_readings
end L4Factoidal.OWL.RdfBased.BooleanTablesTests
