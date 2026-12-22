/-
OWL 2 RDF-Based Semantics, §§4.2 and 5, Table 5.8.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
OWL 2 Structural Specification, §§4.1 and 4.3.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

The range conditions quantify over every pair in the extension. Two
range axioms for one property constrain the same value. Transport the
intersection of the two value spaces through the common embedding.
-/
import L4Factoidal.OWL.RdfBased.JointDatatypes

namespace L4Factoidal.OWL.RdfBased.JointRange
open L4Factoidal.RDF Spec2004 RL JointDatatypes VocabularyTables
open DS Struct.DL.DatatypeVocabulary

variable {o : Options} {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
  {multiple : Bool} {v : Vocabulary} {i : RDF.Interp} {l : Assignment i}
  {p : Parameters i} {e : Domain o → i.idom}
  (sem : Rdf2004.Interpretation (rdf o iri tag r) multiple v l p e)
  {a b c : WfIri} {q t x y : i.idom}

section
include sem

theorem common (ha : a ∈ datatypeNames) (hb : b ∈ datatypeNames)
    (left : i.iext (i.iIri rdfsRange) q (i.iIri a))
    (right : i.iext (i.iIri rdfsRange) q (i.iIri b)) (edge : i.iext q x y) :
    ∃ z, (direct o).space a z ∧ (direct o).space b z ∧ e z = y := by
  have ea := (entry o iri tag r (t := a) (d := DirectMap.meaning (direct o) a)).mpr ⟨ha,rfl⟩
  have eb := (entry o iri tag r (t := b) (d := DirectMap.meaning (direct o) b)).mpr ⟨hb,rfl⟩
  obtain ⟨u,hu,eu⟩ := (sem.values.values _ _ ea y).mp
    (((sem.tables.relations.range _ _).mp left).2.2 x y edge)
  obtain ⟨w,hw,ew⟩ := (sem.values.values _ _ eb y).mp
    (((sem.tables.relations.range _ _).mp right).2.2 x y edge)
  have eq := sem.values.faithful _ _ _ _ _ _ ea eb hu hw (eu.trans ew.symm)
  exact ⟨u,hu,eq.symm ▸ hw,eu⟩

theorem intersection (ha : a ∈ datatypeNames) (hb : b ∈ datatypeNames) (hc : c ∈ datatypeNames)
    (included : ∀ z, (direct o).space a z → (direct o).space b z → (direct o).space c z)
    (left : i.iext (i.iIri rdfsRange) q (i.iIri a))
    (right : i.iext (i.iIri rdfsRange) q (i.iIri b)) :
    i.iext (i.iIri rdfsRange) q (i.iIri c) := by
  have property := ((sem.tables.relations.range _ _).mp left).1
  have cls := (sem.tables.vocabulary.parts.datatype _ (sem.tables.vocabulary.datatypes _ hc)).1
  refine (sem.tables.relations.range _ _).mpr ⟨property,cls,?_⟩
  intro x y edge
  obtain ⟨z,u,w,eq⟩ := common sem ha hb left right edge
  have ec := (entry o iri tag r (t := c) (d := DirectMap.meaning (direct o) c)).mpr ⟨hc,rfl⟩
  exact (sem.values.values _ _ ec _).mpr ⟨z,included z u w,eq⟩

/-- Disjoint ranges force an empty extension. The purported
superproperty still needs to denote a property. -/
theorem empty_subproperty (ha : a ∈ datatypeNames) (hb : b ∈ datatypeNames)
    (apart : ∀ z, (direct o).space a z → (direct o).space b z → False)
    (left : i.iext (i.iIri rdfsRange) q (i.iIri a))
    (right : i.iext (i.iIri rdfsRange) q (i.iIri b))
    (property : icext i t (i.iIri RDFS.rdfProperty)) :
    i.iext (i.iIri rdfsSubPropertyOf) q t := by
  refine (sem.tables.relations.subPropertyOf _ _).mpr
    ⟨((sem.tables.relations.range _ _).mp left).1,property,?_⟩
  intro x y edge
  obtain ⟨z,u,w,_⟩ := common sem ha hb left right edge
  exact (apart z u w).elim
end

theorem real_named (o : Options) (h : RealFamily a.val) : a ∈ datatypeNames :=
  (standard o a).mp ((numeric o).name h)

theorem integer_real (h : Numeric.integerType a) : RealFamily a.val :=
  (Numeric.realFamily_iff a).mpr (.inr (.inr (.inr h)))

theorem integers (o : Options) (ha : Numeric.integerType a)
    (hb : Numeric.integerType b) (hc : Numeric.integerType c)
    (bounds : ∀ z, Numeric.inBounds a z → Numeric.inBounds b z → Numeric.inBounds c z) :
    ∀ z, (direct o).space a z → (direct o).space b z → (direct o).space c z := by
  intro z az bz
  obtain ⟨u,au,rfl⟩ := ((numeric o).space_iff (integer_real ha) _).mp az
  obtain ⟨w,bw,eq⟩ := ((numeric o).space_iff (integer_real hb) _).mp bz
  cases (numeric o).injective eq
  obtain ⟨n,an,rfl⟩ := (Numeric.space_integer ha _).mp au
  exact (numeric o).mem ((Numeric.integer_space_iff hc n).mpr
    (bounds n an ((Numeric.integer_space_iff hb n).mp bw)))

/-- The real and string embeddings have disjoint images in this joint
map. In particular the lexical form "1" can occur in both families. -/
theorem real_string (o : Options) (ha : RealFamily a.val)
    (hb : b = xsdString ∨ b = DS.rdfPlainLiteral) :
    ∀ z, (direct o).space a z → (direct o).space b z → False := by
  intro z az bz
  obtain ⟨u,_,rfl⟩ := ((numeric o).space_iff ha _).mp az
  obtain ⟨w,_,eq⟩ := (((strings o).lift (inclusion o)).space hb).mp bz
  nomatch eq

#print axioms common
#print axioms intersection
#print axioms empty_subproperty
#print axioms integers
#print axioms real_string
end L4Factoidal.OWL.RdfBased.JointRange
