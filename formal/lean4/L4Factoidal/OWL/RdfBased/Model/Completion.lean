/-
OWL 2 RDF-Based Semantics §§4.2–4.5. Construct the RDF, RDFS and
D-interpretation from a carrier. Extract the carrier back from an
arbitrary interpretation. No closed-world or unique-name assumption.
-/
import L4Factoidal.OWL.RdfBased.Model.Carrier
import L4Factoidal.OWL.RdfBased.Model.SchemaLaws

namespace L4Factoidal.OWL.RdfBased.Model.Carrier
open L4Factoidal.RDF Spec2004 L4Factoidal.RDFS

variable {A : Type} {D : Rdf2004.Specification A} {P : Plain → Prop}
    {i : RDF.Interp} {p : Parameters i} {e : A → i.idom} {multiple : Bool}
    {v : Vocabulary} {l : Assignment i}

theorem conditions (h : Carrier D P multiple i p e) :
    DConditions D.data (scope D P) (assignment D e) e where
  toRdfs := schema_of_tables h.tables h.rdf h.schemaNames h.schemaAxioms h.member
  expanded := h.expanded
  faithful := h.faithful
  plainValue _ _ := rfl
  namesDatatype := h.named
  extension := h.extension
  valid := by
    rintro t ⟨d,_,hd,_⟩ x ⟨w,den,read⟩
    rw [h.unique hd den] at read
    exact typed hd read
  invalid := by
    rintro t ⟨d,x,hd,read⟩ w den bad
    rw [h.unique hd den,read] at bad
    contradiction
  datatype := h.datatype

theorem complete (h : Carrier D P multiple i p e) :
    Rdf2004.Interpretation D multiple (scope D P) (assignment D e) p e where
  syntaxValid := h.valid
  names := h.names
  rdf := h.conditions
  coverage := literal_coverage D P
  values := h.values
  unrecognised := by
    rintro t ⟨d,x,entry,read⟩ missing
    exact (missing ⟨_,h.conditions.denotes entry⟩).elim
  mode := h.mode
  tables := h.tables

/-- A smaller set of plain literals still admits the original
embedding. Unlike typed names, plain literals enter Data.Active
independently of the mapped value spaces. -/
theorem extract (h : Rdf2004.Interpretation D multiple v l p e)
    (subset : ∀ a, P a → v.plain a) : Carrier D P multiple i p e where
  names := h.names.mono h.syntaxValid.1
  rdfNames u hu := h.syntaxValid.1 u (h.rdf.names u hu)
  schemaNames u hu := h.syntaxValid.1 u (h.rdf.schemaNames u hu)
  expanded u d hd := h.syntaxValid.1 u (h.rdf.expanded u d hd)
  plainSyntax a ha := h.syntaxValid.2.1 a (subset a ha)
  plain a ha := by
    rw [← h.rdf.plainValue a (subset a ha)]
    exact h.rdf.plain a (subset a ha)
  properties := h.rdf.properties
  axioms := h.rdf.axioms
  schemaAxioms := h.rdf.schemaAxioms
  member := h.rdf.member
  faithful := by
    have active (x : A) : D.data.Active (scope D P) x → D.data.Active v x := by
      rintro (⟨a,m,rfl⟩ | rest)
      · exact .inl ⟨a,subset a m,rfl⟩
      · exact .inr rest
    exact fun x y a b => h.rdf.faithful x y (active x a) (active y b)
  named := h.rdf.namesDatatype
  datatype := h.rdf.datatype
  values := ⟨h.values.covers,fun u d m f x active =>
      h.syntaxValid.1 f (h.values.facetsInVocabulary u d m f x active),
    h.values.faithful,h.values.values,h.values.numbers,h.values.space,h.values.restrictions⟩
  mode := h.mode
  tables := h.tables

/-- In particular we can test the common existence obligation in
AliasReduction without ever supplying a lexical assignment function. -/
theorem empty_iff :
    Rdf2004.Consistent D multiple (fun _ => False) ↔
      ∃ (i : RDF.Interp) (p : Parameters i) (e : A → i.idom), Carrier D (fun _ => False) multiple i p e := by
  constructor
  · rintro ⟨_,i,_,p,e,h,_⟩
    exact ⟨i,p,e,extract h (fun _ impossible => impossible.elim)⟩
  · rintro ⟨i,p,e,h⟩
    exact ⟨_,_,_,_,_,h.complete,fun _ impossible => impossible.elim⟩

#print axioms conditions
#print axioms complete
#print axioms extract
#print axioms empty_iff
end L4Factoidal.OWL.RdfBased.Model.Carrier
