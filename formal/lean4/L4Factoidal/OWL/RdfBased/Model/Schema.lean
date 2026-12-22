/-
RDF Semantics, §§3.1 and 4.1 (10 February 2004).
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

Check the RDF and RDFS background for the §5 candidate interpretation.
The literal assignments and datatype-map conditions are separate.
-/
import L4Factoidal.OWL.RdfBased.Model.Interpretation
import L4Factoidal.RDF.Spec2004

namespace L4Factoidal.OWL.RdfBased.Model
open L4Factoidal.RDF Spec2004 L4Factoidal.RDFS

/-- All container members, including those absent from any finite
input graph, denote the same empty property in this model. -/
theorem member_name {u : WfIri} (h : IsRdfMemberIri u) : name u = prop 24 := by
  have mark : u.val.toByteArray.data.toList[43]? = some 95 := by
    obtain ⟨n,eq,_⟩ := h
    rw [eq]
    simp only [rdfMemberIriStr,String.toByteArray_append,ByteArray.data_append,
      Array.toList_append,List.append_assoc]
    have len : rdfNamespace.toByteArray.data.toList.length = 43 := by decide +kernel
    rw [← len,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  unfold name
  simp [mark]

/-- Only ordinary properties with indices 0 through 4 occur as
predicates in the RDF and RDFS axiom tables. -/
private def row (x r y : Node) : Bool :=
  let k := (point r).val
  decide (k ≤ 4) && bit (lower k) (point x) (point y)

private theorem of_row (x r y : Node) (h : row x r y = true) : model.iext r x y := by
  obtain ⟨bound,hit⟩ := Bool.and_eq_true_iff.mp h
  have hk : (point r).val ≤ 4 := of_decide_eq_true bound
  let p : Pred := ⟨(point r).val,by omega⟩
  have eq : r = prop p := point_eq_of_lt (by omega)
  rw [eq,prop_edge,ordinary (by simp only [p]; omega)]
  exact hit

private def fixedRow (r : WfIri × WfIri × WfIri) : Bool :=
  row (name r.1) (name r.2.1) (name r.2.2)

private theorem rdfFixed : rdfRows.all fixedRow = true := by decide +kernel
private theorem rdfsFixed : rdfsRows.all fixedRow = true := by decide +kernel

theorem rdf_rows : GraphDen.Satisfies model rdfAxioms := by
  refine ⟨fun _ => nil,?_⟩
  intro t hit
  obtain ⟨s,p,o,rfl,_⟩ := rdfAxioms_over hit
  change model.iext (name p) (name s) (name o)
  rcases (mem_rdfAxioms s p o).mp hit with fixed | ⟨idx,rfl,rfl⟩
  · exact of_row _ _ _ (List.all_eq_true.mp rdfFixed (s,p,o) fixed)
  · rw [member_name idx]
    exact of_row _ _ _ (by decide +kernel)

theorem rdfs_rows : GraphDen.Satisfies model rdfsAxioms := by
  refine ⟨fun _ => nil,?_⟩
  intro t hit
  obtain ⟨s,p,o,rfl,_⟩ := rdfsAxioms_over hit
  change model.iext (name p) (name s) (name o)
  rcases (mem_rdfsAxioms s p o).mp hit with fixed | ⟨idx,other⟩
  · exact of_row _ _ _ (List.all_eq_true.mp rdfsFixed (s,p,o) fixed)
  · rw [member_name idx]
    rcases other with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      exact of_row _ _ _ (by decide +kernel)

private theorem container {x : Node} (h : TypeOf model x rdfsContainerMembershipProperty) :
    x = prop 24 := by
  have eq : name rdfsContainerMembershipProperty = cls 7 := by decide +kernel
  change icext model x (name rdfsContainerMembershipProperty) at h
  rw [eq,classOf] at h
  have only : ∀ a : Point, (ext 7).testBit a.val = true → a = pp 24 := by decide +kernel
  exact (@point_eq_fixed x ⟨24,by decide⟩).mp (only (point x) h)

theorem schema {p : Parameters model} {v : Vocabulary} {l : Assignment model}
    {xml : String → Option Node} (ht : SemanticTables model p)
    (rdf : Rdf v l (fun x => TypeOf model x rdfsLiteral) xml)
    (schemaNames : ∀ u, rdfsVocabulary u → v.iri u) : Rdfs v l xml where
  toRdf := rdf
  schemaNames := schemaNames
  schemaAxioms := rdfs_rows
  resource := ht.vocabulary.classes.resource.2
  domain p c x y h := ((ht.relations.domain p c).mp h).2.2 x y
  range p c x y h := ((ht.relations.range p c).mp h).2.2 x y
  subPropRefl p hp := (ht.relations.subPropertyOf p p).mpr ⟨hp,hp,fun _ _ h => h⟩
  subPropTrans p q r pq qr := by
    obtain ⟨hp,_,left⟩ := (ht.relations.subPropertyOf p q).mp pq
    obtain ⟨_,hr,right⟩ := (ht.relations.subPropertyOf q r).mp qr
    exact (ht.relations.subPropertyOf p r).mpr ⟨hp,hr,fun x y h => right x y (left x y h)⟩
  subProp p q := (ht.relations.subPropertyOf p q).mp
  classResource c hc := (ht.relations.subClassOf c _).mpr
    ⟨hc,ht.vocabulary.classes.resource.1,fun x _ => ht.vocabulary.classes.resource.2 x⟩
  subClassRefl c hc := (ht.relations.subClassOf c c).mpr ⟨hc,hc,fun _ h => h⟩
  subClassTrans a b c ab bc := by
    obtain ⟨ha,_,left⟩ := (ht.relations.subClassOf a b).mp ab
    obtain ⟨_,hc,right⟩ := (ht.relations.subClassOf b c).mp bc
    exact (ht.relations.subClassOf a c).mpr ⟨ha,hc,fun x h => right x (left x h)⟩
  subClass c d := (ht.relations.subClassOf c d).mp
  member x hx := by
    rw [container hx]
    change model.iext (name rdfsSubPropertyOf) _ (name rdfsMember)
    exact of_row _ _ _ (by decide +kernel)
  literal c hc := (ht.relations.subClassOf c _).mpr
    ⟨(ht.vocabulary.parts.datatype _ hc).1,
      (ht.vocabulary.parts.datatype _ ht.vocabulary.classes.literal).1,
      (ht.vocabulary.parts.datatype _ hc).2⟩

#print axioms member_name
#print axioms rdf_rows
#print axioms rdfs_rows
#print axioms schema

end L4Factoidal.OWL.RdfBased.Model
