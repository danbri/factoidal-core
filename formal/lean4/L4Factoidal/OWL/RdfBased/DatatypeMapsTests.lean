import L4Factoidal.OWL.RdfBased.DatatypeMaps
import L4Factoidal.OWL.RdfBased.FacetConsequences

namespace L4Factoidal.OWL.RdfBased.DatatypeMaps.Tests
open L4Factoidal.RDF RL VocabularyTables

/-- A two-element carrier distinguishes one value from the value
constraining it. The second datatype need not have a spelling for its
value. These small tests concern facet coverage alone. -/
private def first : Datatype Bool where
  value := (· = true)
  lexical s := if s = "yes" then some true else none
  inSpace := by intro s x hit; split at hit <;> simp_all
  facet f v := f = owlHasValue ∧ v = false
  restricts _ _ x := x = true
  subset := fun _ _ _ _ h => h

private def second : Datatype Bool where
  value := (· = false)
  lexical _ := none
  inSpace := by simp
  facet _ _ := False
  restricts _ _ _ := False
  subset := by simp

theorem alone : ¬ CoversFacets (fun _ => some first) := by
  intro covers
  obtain ⟨_,e,eq,hit⟩ := covers xsdString first rfl owlHasValue false ⟨rfl,rfl⟩
  cases eq
  contradiction

theorem together :
    CoversFacets (fun u => if u = xsdString then some first else some second) := by
  intro u d hd f v pair
  dsimp only at hd
  split at hd <;> cases hd
  · exact ⟨xsdBoolean,second,if_neg (by decide : xsdBoolean ≠ xsdString),pair.2⟩
  · exact False.elim pair

-- Look up the datatype's denotation even when the lexical datatype
-- IRI itself is absent from the map.
example {i : RDF.Interp} (same : i.iIri xsdBoolean = i.iIri xsdString) :
    Reads (fun u => if u = xsdBoolean then some first else none) ⟨fun _ => True,fun _ => True⟩ i
      (Literal.string "yes") true :=
  ⟨.inl trivial,xsdBoolean,first,by simp,same,rfl⟩

-- A totalised IS cannot supply an alias for an absent IRI.
example {i : RDF.Interp} :
    ¬ Reads (fun u => if u = xsdBoolean then some first else none)
      ⟨fun _ => False,fun _ => True⟩ i (Literal.string "yes") true := by
  rintro ⟨h | ⟨d,entry⟩,_⟩
  · exact h
  · change (if xsdString = xsdBoolean then some first else none) = some d at entry
    rw [if_neg (by decide : xsdString ≠ xsdBoolean)] at entry
    contradiction

/-- The interaction of Tables 5.3 and 5.7 can be stated relative to
a specific datatype map. A typed literal outside LV is incompatible
with any nonempty reading, regardless of the selected facets. -/
theorem incompatible {A : Type} {ref : Reference A} {m : Map A} {v : Vocabulary}
    {i : RDF.Interp} {p : Parameters i} {embed : A → i.idom}
    (real : Realises ref m v i p embed) (tables : SemanticTables i p)
    {l : WfLiteral} (typed : v.typed l) (bad : ¬ ∃ x, Reads m v i l x)
    {z d s u : i.idom} {us : List i.idom}
    (base : i.iext (i.iIri owlOnDatatype) z d)
    (decl : i.iext (i.iIri owlWithRestrictions) z s)
    (seq : SeqIs i s (u :: us)) : False :=
  tables.no_nonliteral base decl seq (real.invalid l typed bad)

#print axioms alone
#print axioms together
#print axioms incompatible
end L4Factoidal.OWL.RdfBased.DatatypeMaps.Tests
