/-
OWL 2 Direct Semantics (2012), §§2.1–2.2.
OWL 2 RDF-Based Semantics (2012), §§4.1–4.4 and 5.1–5.3.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Take IR as the object sort and a separate copy of LV as the data
sort. Both sorts map into IR. The images can overlap. Use one fixed
Direct datatype map and its associated RDF-Based specification.
-/
import L4Factoidal.OWL.CorrespondenceObjects
import L4Factoidal.OWL.RdfBased.DirectReference

namespace L4Factoidal.OWL.Correspondence
open L4Factoidal.RDF Struct RdfBased RL

abbrev LiteralDomain (i : RDF.Interp) := {y : i.idom // icext i y (i.iIri RDFS.rdfsLiteral)}

def literalEmbedding (i : RDF.Interp) : ValueEmbedding (LiteralDomain i) i where
  val := Subtype.val
  inj _ _ := Subtype.ext
  literal y := y.property

variable {V : Type} {D : DS.DatatypeMap V} {i : RDF.Interp}
    {v : Spec2004.Vocabulary} {l : Spec2004.Assignment i}
    {params : Parameters i} {embed : V → i.idom} {multiple : Bool}
    (S : DirectReference.Source D) (r : Spec2004.Reading)
    (xml : DS.XmlLiteral.Laws S.xmlSyntax (S.excluded r) D)
    (sem : Rdf2004.Interpretation (DirectReference.spec S r xml) multiple v l params embed)

private theorem entry {u : WfIri} (hu : D.names u) :
    (DirectReference.spec S r xml).map u = some (DirectMap.meaning D u) :=
  (DirectReference.mapped S r xml).mpr ⟨hu,rfl⟩

/-- LV contains the denotation of zero independently of the input literals. -/
def zeroValue {p : Parameters i} (h : SemanticTables i p) : LiteralDomain i :=
  ⟨p.numbers.value 0, (h.vocabulary.datatype xsdNonNegativeInteger (by decide)).2 _
    ((p.numbers.extension _).mpr ⟨0,rfl⟩)⟩

/-- Totalise on carrier elements that do not belong to any value space.
Only the action on actual values matters to the interpretation. -/
noncomputable def asValue {p : Parameters i} (h : SemanticTables i p)
    (z : i.idom) : LiteralDomain i := by
  classical
  exact if lv : icext i z (i.iIri RDFS.rdfsLiteral) then ⟨z,lv⟩ else zeroValue h

include sem in
theorem value_eq {u : WfIri} {a : V} (ha : D.space u a) :
    (asValue sem.tables (embed a)).val = embed a := by
  have hu := D.space_name ha
  have hit := (sem.values.values u _ (entry S r xml hu) _).mpr ⟨a,ha,rfl⟩
  have lv := (sem.tables.vocabulary.datatype u ((S.names_iff u).mp hu)).2 _ hit
  simp only [asValue,dif_pos lv]

variable (voc : DS.Vocabulary D) (anon : String → i.idom)

/-- Interpretation construction.
Says: for a common standard datatype map an RDF-Based interpretation
induces a Direct interpretation. Use all resources for NAMED and
restrict the second argument of data properties to the copy of LV.
Does not say: a structural ontology or its translation is satisfied.
Typing, scope and graph witnesses require separate proofs. -/
noncomputable def reduct : DS.Interpretation voc i.idom (LiteralDomain i) where
  objNonempty := ⟨i.idomWit⟩
  defaultData := zeroValue sem.tables
  embed a := asValue sem.tables (embed a)
  injective := by
    intro t u a b ha hb eq
    have same := congrArg Subtype.val eq
    rw [value_eq S r xml sem ha,value_eq S r xml sem hb] at same
    exact sem.values.faithful t _ u _ a b (entry S r xml (D.space_name ha))
      (entry S r xml (D.space_name hb)) ha hb same
  cls u x := icext i x (i.iIri u)
  obj u := i.iext (i.iIri u)
  dp u x y := i.iext (i.iIri u) x y.val
  named := i.iIri
  anonymous := anon
  datatype u y := icext i y.val (i.iIri u)
  isNamed _ := True
  thing := sem.tables.vocabulary.classes.thing.2
  nothing := sem.tables.vocabulary.classes.nothing.2
  topObject := sem.tables.vocabulary.properties.topObjectProperty.2
  bottomObject := sem.tables.vocabulary.properties.bottomObjectProperty.2
  topData x y := (sem.tables.vocabulary.properties.topDataProperty.2 x _).mpr y.property
  bottomData x y := sem.tables.vocabulary.properties.bottomDataProperty.2 x _
  literalTop y := y.property
  agrees := by
    intro u hu y
    rw [sem.values.values u _ (entry S r xml hu)]
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    rw [Subtype.ext_iff,value_eq S r xml sem ha]
  named_mem _ _ := trivial

local notation "J" => reduct S r xml sem voc anon

theorem reduct_role (u : WfIri) : Role J i id (.prop u) (i.iIri u) := by
  intro x z
  exact ⟨fun hit => ⟨z,hit,rfl⟩,fun ⟨_,hit,eq⟩ => eq ▸ hit⟩

theorem reduct_class {values : Option (ValueEmbedding (LiteralDomain i) i)} (u : WfIri) :
    Aligned J i id params values (.cls u) (i.iIri u) :=
  .named u fun _ => Iff.rfl

theorem reduct_datatype (u : WfIri) :
    RangeAligned J i (literalEmbedding i) params (.datatype u) (i.iIri u) :=
  .named u fun _ => Iff.rfl

/-- The data-property type enforces closure on LV for every subject. -/
theorem reduct_data_role (u : WfIri) (typed : icext i (i.iIri u) (i.iIri owlDatatypeProperty)) :
    DataRole J i id (literalEmbedding i) u := by
  intro x z
  constructor
  · intro hit
    have lv := (sem.tables.vocabulary.parts.dataProperty _ typed).2 x z hit
    exact ⟨⟨z,lv⟩,hit,rfl⟩
  · rintro ⟨y,hit,rfl⟩
    exact hit

#print axioms value_eq
#print axioms reduct
#print axioms reduct_role
#print axioms reduct_class
#print axioms reduct_datatype
#print axioms reduct_data_role
end L4Factoidal.OWL.Correspondence
