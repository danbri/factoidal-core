import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.Rdf2004.Tests
open L4Factoidal.RDF Spec2004 RL
open L4Factoidal.RDFS (rdfsLiteral)

variable {A : Type} {D : Specification A} {v : Vocabulary} {i : RDF.Interp}
  {l : Assignment i} {p : Parameters i} {e : A → i.idom} {multiple : Bool}

private def prop : WfIri := ⟨"urn:example:p",rfl⟩
private def aliasName : WfIri := ⟨"urn:example:alias",rfl⟩
private def subject : Subject := .bnode "b"

-- A perfectly good RDF literal term, even though owl:real supplies no
-- lexical forms. Table 5.1 forces a contradiction at a data property.
private def bad (s : String) : Graph2004 :=
  (Graph2004.singleton ⟨subject,prop,.typed ⟨s,realName⟩⟩).union
    (Graph2004.singleton ⟨.iri prop,rdfType,.iri owlDatatypeProperty⟩)

theorem bad_real (D : Specification A) (multiple : Bool) (s : String) :
    ¬ Consistent D multiple (· = bad s) := by
  obtain ⟨k,hk,_,lex⟩ := D.standard_entry realName (by decide)
  exact no_invalid_data_edge D multiple (r := prop) (s := subject)
    (t := ⟨s,realName⟩) hk ((lex s).trans (D.real s)) (.inr rfl) (.inl rfl)

/-- IS is totalised in the common carrier. A coincidental equality at
a URI outside its actual domain cannot support a reading. -/
theorem hidden (sem : Interpretation D multiple v l p e)
    (hidden : ¬ v.iri aliasName) (typed : v.typed ⟨"a",aliasName⟩) :
    ¬ TypeOf i (l.typed ⟨"a",aliasName⟩) rdfsLiteral := by
  intro mem
  obtain ⟨_,_,denotes,_⟩ := (sem.literal_iff typed).mp mem
  exact hidden denotes.1

/-- An in-scope alias works without requiring it to occur in D. -/
theorem visible (sem : Interpretation D multiple v l p e) (shown : v.iri aliasName)
    (same : i.iIri aliasName = i.iIri xsdString) (typed : v.typed ⟨"a",aliasName⟩)
    (read : (D.ref.meaning xsdString).lexical "a" = some (D.data.plain ⟨"a",none⟩)) :
    TypeOf i (l.typed ⟨"a",aliasName⟩) rdfsLiteral := by
  obtain ⟨k,hk,_,lex⟩ := D.standard_entry xsdString (by decide)
  exact (sem.literal_iff typed).mpr
    ⟨_,k,⟨shown,xsdString,hk,same.symm⟩,(lex "a").trans read⟩

/-- No graph name may be inferred merely from having a total IS. -/
example (missing : ¬ v.iri prop) :
    ¬ Satisfies D multiple v l p e (Graph2004.singleton ⟨subject,prop,.iri xsdString⟩) :=
  fun sat => missing (sat.2.1 _ rfl).2.1

example (D : Specification A) (multiple : Bool) (g h : Graph2004) :
    Consistent D multiple (· = g.merge h) ↔ Consistent D multiple (fun k => k = h ∨ k = g) := by
  rw [consistent_merge (Graph2004.merge_spec g h)]
  simp only [or_comm]

#print axioms bad_real
#print axioms hidden
#print axioms visible
end L4Factoidal.OWL.RdfBased.Rdf2004.Tests
