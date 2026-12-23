/-
OWL 2 Direct Semantics (2012), §2.2.3 Table 4.
OWL 2 RDF-Based Semantics (2012), Table 5.6.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Unary data restrictions use owl:onProperty. Use one embedding of
the data domain into LV, including for properties with no values
and for literals that have different spellings but the same value.
-/
import L4Factoidal.OWL.CorrespondenceRanges

namespace L4Factoidal.OWL.Correspondence
open L4Factoidal.RDF Struct RdfBased RL RdfBased.RestrictionTables

/-- Table 4 distinguishes restrictions with and without a qualifier. -/
def dataCounted (b : Bound) (n : Nat) (p : WfIri) (r : Option DataRange) : ClassExpr :=
  match b with
  | .minimum => .dataMinCard n p r
  | .maximum => .dataMaxCard n p r
  | .exactly => .dataExactCard n p r

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    (I : DS.Interpretation v Obj Data) (i : RDF.Interp) (e : Obj → i.idom)
    (d : ValueEmbedding Data i) (params : Parameters i)

theorem dataCounted_iff (b : Bound) (n : Nat) (p : WfIri) (r : Option DataRange) (x : Obj) :
    I.expr (dataCounted b n p r) x ↔ b.holds n (I.dataFillers x p r) := by
  cases b <;> simp only [dataCounted, DS.Interpretation.expr, Bound.holds]

def DataRole (p : WfIri) : Prop :=
  ∀ x, Image d.val (I.dp p x) (i.iext (i.iIri p) (e x))

/-- The quantifiers in Direct Semantics range over data values.
The RDF table counts all successors for an unqualified restriction
and expressly intersects the qualifier with LV for onDataRange. -/
inductive DataAligned : ClassExpr → i.idom → Prop where
  | someValues {z f : i.idom} {p : WfIri} {r : DataRange}
      (onP : i.iext (i.iIri owlOnProperty) z (i.iIri p)) (role : DataRole I i e d p)
      (edge : i.iext (i.iIri owlSomeValuesFrom) z f) (part : RangeAligned I i d params r f) :
      DataAligned (.dataSomeValuesFrom [p] r) z
  | allValues {z f : i.idom} {p : WfIri} {r : DataRange}
      (onP : i.iext (i.iIri owlOnProperty) z (i.iIri p)) (role : DataRole I i e d p)
      (edge : i.iext (i.iIri owlAllValuesFrom) z f) (part : RangeAligned I i d params r f) :
      DataAligned (.dataAllValuesFrom [p] r) z
  | value {z : i.idom} {p : WfIri} (l : WfLiteral)
      (onP : i.iext (i.iIri owlOnProperty) z (i.iIri p))
      (agree : ∀ x y, I.dp p x y ↔ i.iext (i.iIri p) (e x) (d.val y))
      (edge : i.iext (i.iIri owlHasValue) z (d.val (I.literal l))) :
      DataAligned (.dataHasValue p l) z
  | cardinality {z : i.idom} {p : WfIri} (b : Bound) (n : Nat)
      (onP : i.iext (i.iIri owlOnProperty) z (i.iIri p)) (role : DataRole I i e d p)
      (edge : i.iext (i.iIri b.predicate) z (params.numbers.value n)) :
      DataAligned (dataCounted b n p none) z
  | qualified {z f : i.idom} {p : WfIri} {r : DataRange} (b : Bound) (n : Nat)
      (onP : i.iext (i.iIri owlOnProperty) z (i.iIri p)) (role : DataRole I i e d p)
      (edge : i.iext (i.iIri b.qualified) z (params.numbers.value n))
      (onD : i.iext (i.iIri VocabularyTables.owlOnDataRange) z f)
      (part : RangeAligned I i d params r f) :
      DataAligned (dataCounted b n p (some r)) z

variable {I i e d params}

/-- Data restrictions.
Says: for unary data ranges, the embedded object has the same
membership in the aligned restriction. Every distinct data value
contributes at most once to a count.
Does not say: arbitrary tuple extensions have Direct counterparts. -/
theorem DataAligned.extension {c : ClassExpr} {z : i.idom}
    (a : DataAligned I i e d params c z) (h : SemanticTables i params) (x : Obj) :
    I.expr c x ↔ icext i (e x) z := by
  cases a with
  | someValues onP role edge part =>
    rw [DS.Interpretation.expr,h.restrictions.someValues _ _ _ edge onP]
    simpa using (role x).some_iff (part.extension h)
  | allValues onP role edge part =>
    rw [DS.Interpretation.expr,h.restrictions.allValues _ _ _ edge onP]
    simpa using (role x).all_iff (part.extension h)
  | value l onP agree edge =>
    rw [DS.Interpretation.expr,h.restrictions.hasValue _ _ _ edge onP]
    exact agree _ _
  | cardinality b n onP role edge =>
    rw [dataCounted_iff,h.restrictions.cardinality b _ _ _ edge onP]
    unfold DS.Interpretation.dataFillers
    simpa using (role x).holds d.inj b n
  | @qualified z f p r b n onP role edge onD part =>
    rw [dataCounted_iff,(h.restrictions.onData b _ _ _ _ edge onP onD).2]
    have same (y : Data) : I.range r y ↔
        icext i (d.val y) (i.iIri RDFS.rdfsLiteral) ∧ icext i (d.val y) f :=
      (part.extension h y).trans (and_iff_right (d.literal y)).symm
    unfold DS.Interpretation.dataFillers
    simpa [and_left_comm] using ((role x).filter (F := fun z =>
      icext i z (i.iIri RDFS.rdfsLiteral) ∧ icext i z f) same).holds d.inj b n

#print axioms dataCounted_iff
#print axioms DataAligned.extension
end L4Factoidal.OWL.Correspondence
