/-
RDF Semantics §§3.1, 4.1, 5.1 (10 February 2004).
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

The optional change to rdf:first preserves each of its three axioms.
The empty object property is a property with the required domain and
range by OWL 2 RDF-Based Semantics, Tables 5.3 and 5.8. All other
axiomatic triples, including those for each rdf:_n, keep the same
denotations. The plain literals are unchanged. The new typed vocabulary
retains only previously scoped literals with a mapped datatype name.
This prevents a new alias from imposing a new lexical interpretation.
-/
import L4Factoidal.OWL.RdfBased.Rename

namespace L4Factoidal.OWL.RdfBased.Rename
open L4Factoidal.RDF Spec2004

private theorem keep_numbered {u : WfIri} (h : IsRdfMemberIri u) : keep u = true := by
  obtain ⟨n,eq,_⟩ := h
  have len : rdfNamespace.toByteArray.data.toList.length ≤ (rdfNamespace ++ "_").toByteArray.data.toList.length := by decide +kernel
  apply Bool.or_eq_true_iff.mpr
  left
  apply Bool.or_eq_true_iff.mpr
  left
  apply Bool.or_eq_true_iff.mpr
  left
  simp only [starts]
  rw [eq,rdfMemberIriStr,String.toByteArray_append,ByteArray.data_append,Array.toList_append,
    List.take_append_of_le_length len]
  decide +kernel

private theorem keep_rdf (u : WfIri) (h : rdfVocabulary u ∨ rdfsVocabulary u) :
    keep u = true := by
  rcases h with (fixed | numbered) | schema
  · exact List.all_eq_true.mp (show Spec2004.rdfNames.all keep = true by decide +kernel) _ fixed
  · exact keep_numbered numbered
  · exact List.all_eq_true.mp (show rdfsNames.all keep = true by decide +kernel) _ schema

private theorem fixed_numbered (f : Change) {u : WfIri} (h : IsRdfMemberIri u) :
    target f u = u := by
  have ne : u ≠ RL.rdfFirst := by
    rintro rfl
    exact (by decide +kernel : (memberDigits? RL.rdfFirst.val).isSome ≠ true)
      ((memberDigits_isSome_iff _).mpr h)
  rw [target,if_pos (keep_numbered h),if_neg ne]

/-- In the finite axiom tables rdf:first only occurs as the subject
of a property typing or a domain or range declaration. -/
private def rowShape (r : WfIri × WfIri × WfIri) : Bool :=
  decide (r.2.1 ≠ RL.rdfFirst ∧ r.2.2 ≠ RL.rdfFirst ∧
    (r.1 ≠ RL.rdfFirst ∨ (r.2.1 = RDFS.rdfType ∧ r.2.2 = RDFS.rdfProperty) ∨
      r.2.1 = RDFS.rdfsDomain ∨ r.2.1 = RDFS.rdfsRange))

private theorem shapes : (rdfRows ++ rdfsRows).all rowShape = true := by decide +kernel

private theorem preserve_row {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    (f : Change) (s q o : WfIri)
    (hs : rdfVocabulary s ∨ rdfsVocabulary s) (hq : rdfVocabulary q ∨ rdfsVocabulary q)
    (ho : rdfVocabulary o ∨ rdfsVocabulary o) (row : (s,q,o) ∈ rdfRows ++ rdfsRows)
    (given : i.iext (i.iIri q) (i.iIri s) (i.iIri o)) :
    i.iext (i.iIri (target f q)) (i.iIri (target f s)) (i.iIri (target f o)) := by
  have shape := List.all_eq_true.mp shapes (s,q,o) row
  simp only [rowShape,decide_eq_true_eq] at shape
  obtain ⟨nq,no,which⟩ := shape
  simp only [target,keep_rdf s hs,keep_rdf q hq,keep_rdf o ho,if_true,if_neg nq,if_neg no]
  split
  · rename_i eq
    subst s
    split
    · obtain ⟨prop,empty⟩ := h.vocabulary.properties.bottomObjectProperty
      rcases which.resolve_left (fun ne => ne rfl) with ⟨rfl,rfl⟩ | rfl | rfl
      · exact prop
      · have cls := ((h.relations.domain _ _).mp given).2.1
        exact (h.relations.domain _ _).mpr ⟨prop,cls,fun x y edge => (empty x y edge).elim⟩
      · have cls := ((h.relations.range _ _).mp given).2.1
        exact (h.relations.range _ _).mpr ⟨prop,cls,fun x y edge => (empty x y edge).elim⟩
    · exact given
  · exact given

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool} {v : Vocabulary}
  {i : RDF.Interp} {l : Assignment i} {p : Parameters i} {embed : A → i.idom}
  {f : Change}

/-- The infinite family in the axioms is handled by its common prefix.
Only the finite rows require special treatment of rdf:first. -/
private theorem schema (h : Rdf2004.Interpretation D multiple v l p embed) (f : Change) :
    Rdfs (vocab D v) (assign l f) (D.data.xml (i := rename i f) embed) where
  names u hu := h.syntaxValid.1 u (h.rdf.names u hu)
  properties := h.rdf.properties
  plain := h.rdf.plain
  distinct := h.rdf.distinct
  xmlInjective s t y hs ht := h.rdf.xmlInjective s t y hs.1 ht.1
  xmlNotString s t y hs := h.rdf.xmlNotString s t y hs.1
  wellTyped t ht := h.rdf.wellTyped t ht.1
  illTyped t ht := h.rdf.illTyped t ht.1
  axioms := by
    obtain ⟨a,holds⟩ := h.rdf.axioms
    refine ⟨a,?_⟩
    intro t mem
    obtain ⟨s,q,o,rfl,hs,hq,ho⟩ := rdfAxioms_over mem
    rcases (mem_rdfAxioms s q o).mp mem with row | ⟨idx,rfl,rfl⟩
    · exact preserve_row h.tables f s q o (.inl hs) (.inl hq) (.inl ho)
        (List.mem_append_left _ row) (holds _ mem)
    · change i.iext (i.iIri RDFS.rdfType) (i.iIri (target f s)) (i.iIri RDFS.rdfProperty)
      rw [fixed_numbered f idx]
      exact holds _ mem
  schemaNames u hu := h.syntaxValid.1 u (h.rdf.schemaNames u hu)
  schemaAxioms := by
    obtain ⟨a,holds⟩ := h.rdf.schemaAxioms
    refine ⟨a,?_⟩
    intro t mem
    obtain ⟨s,q,o,rfl,hs,hq,ho⟩ := rdfsAxioms_over mem
    rcases (mem_rdfsAxioms s q o).mp mem with row | ⟨idx,roles⟩
    · exact preserve_row h.tables f s q o hs hq ho (List.mem_append_right _ row) (holds _ mem)
    · change i.iext (i.iIri (target f q)) (i.iIri (target f s)) (i.iIri (target f o))
      rw [fixed_numbered f idx]
      rcases roles with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact holds _ mem
  resource := h.rdf.resource
  domain := h.rdf.domain
  range := h.rdf.range
  subPropRefl := h.rdf.subPropRefl
  subPropTrans := h.rdf.subPropTrans
  subProp := h.rdf.subProp
  classResource := h.rdf.classResource
  subClassRefl := h.rdf.subClassRefl
  subClassTrans := h.rdf.subClassTrans
  subClass := h.rdf.subClass
  member := h.rdf.member
  literal := h.rdf.literal

/-- Both the literal's own datatype name and any mapped witness to
its interpretation remain fixed. The two names may differ. -/
private theorem reflects (h : DConditions D.data v l embed) (fix : Fixes D f)
    {t : Typed} (ht : (vocab D v).typed t) {d : A}
    (hd : D.data.Denotes (vocab D v) (rename i f) t.datatype d) :
    D.data.Denotes v i t.datatype d := by
  obtain ⟨k,hk⟩ := ht.2
  obtain ⟨_,w,hw,eq⟩ := hd
  change i.iIri (target f w) = i.iIri (target f t.datatype) at eq
  rw [fix w d hw,fix t.datatype k hk] at eq
  exact ⟨h.expanded _ _ hk,w,hw,eq⟩

/-- Transport RDF 2004 D-interpretation conditions for the same
datatype map, embedding and literal assignments. -/
theorem rdf (h : Rdf2004.Interpretation D multiple v l p embed) (fix : Fixes D f) :
    DConditions D.data (vocab D v) (assign l f) embed where
  toRdfs := schema h f
  expanded u d entry := h.syntaxValid.1 u (h.rdf.expanded u d entry)
  faithful := h.rdf.faithful
  plainValue := h.rdf.plainValue
  namesDatatype u d entry := by
    change i.iIri (target f u) = embed d
    rw [fix u d entry]
    exact h.rdf.namesDatatype u d entry
  extension u d entry y := by
    change icext i y (i.iIri (target f u)) ↔ _
    rw [fix u d entry]
    exact h.rdf.extension u d entry y
  valid t ht x read := by
    obtain ⟨d,hd,lex⟩ := read
    exact h.rdf.valid t ht.1 x ⟨d,reflects h.rdf fix ht hd,lex⟩
  invalid t ht d hd bad := h.rdf.invalid t ht.1 d (reflects h.rdf fix ht hd) bad
  datatype u d entry := by
    change TypeOf i (i.iIri (target f u)) RDFS.rdfsDatatype
    rw [fix u d entry]
    exact h.rdf.datatype u d entry

#print axioms rdf
end L4Factoidal.OWL.RdfBased.Rename
