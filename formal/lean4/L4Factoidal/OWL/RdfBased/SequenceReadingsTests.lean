/-
Control the boundary between the §5 sequence convention, the
additional OWL table conditions and two concrete interpretations.
-/
import L4Factoidal.OWL.RdfBased.SequenceReadings
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenListCarrier

namespace L4Factoidal.OWL.RdfBased.SequenceReadingsTests
open L4Factoidal.RDF RL Model.Expanded

/-- Only the RDF reduct is supplied. It allows a choice of multiple
first values at every position, including at the terminal resource. -/
private def bare : RDF.Interp where
  idom := Bool
  idomWit := false
  iIri _ := false
  iLit _ := false
  iTt _ _ _ := false
  iext _ _ _ := True

theorem multiple_readings :
    IndexedSequence bare false [] ∧ IndexedSequence bare false [true] ∧
      IndexedSequence bare false [false,false] :=
  ⟨indexed_iff.mpr rfl, indexed_iff.mpr ⟨false,trivial,trivial,rfl⟩,
   indexed_iff.mpr ⟨false,trivial,trivial,false,trivial,trivial,rfl⟩⟩

theorem incompatible (p : Parameters bare) : ¬ SemanticTables bare p := by
  intro h
  exact List.cons_ne_nil _ _ (h.nil_only (indexed_iff.mp multiple_readings.2.1))

theorem cannot_close {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    {x y t : i.idom}
    (f : i.iext (i.iIri rdfFirst) (i.iIri rdfNil) x)
    (r : i.iext (i.iIri rdfRest) (i.iIri rdfNil) t)
    (f' : i.iext (i.iIri rdfFirst) t y) (r' : i.iext (i.iIri rdfRest) t (i.iIri rdfNil)) :
    False :=
  h.nil_rest_unreadable (xs := [y]) f r ⟨_,f',r',rfl⟩

variable {M : Family} (lit : WfLiteral → U M)

/-- A two-step reading really does exist in the collection model.
The equal entries occupy different positions. -/
theorem two_positions :
    IndexedSequence (ClassList.interp lit) (cls 13) [cls 4, cls 4] := by
  apply indexed_iff.mpr
  refine ⟨cls 14,(ClassList.first lit _ _).mpr (.inl ⟨?_,rfl⟩),(ClassList.rest lit _ _).mpr (.inl ?_),
    Model.Expanded.nil,(ClassList.first lit _ _).mpr (.inl ⟨?_,rfl⟩),
    (ClassList.rest lit _ _).mpr (.inr ⟨.inl rfl,rfl⟩),rfl⟩
  · exact (by decide : ClassList.position 38)
  · exact ⟨(by decide : 34 ≤ 38),(by decide : 38 < 39),rfl⟩
  · exact (by decide : ClassList.position 39)

/-- Sequence witness.
Says: the seventh cell reads as a singleton containing the empty class.
Does not say: a singleton with an empty member reads as the empty sequence. -/
theorem empty_class_singleton :
    IndexedSequence (ClassList.interp lit) (cls 15) [cls 5] := by
  apply indexed_iff.mpr
  exact ⟨Model.Expanded.nil,(ClassList.first lit _ _).mpr (.inr ⟨rfl,rfl⟩),
    (ClassList.rest lit _ _).mpr (.inr ⟨.inr rfl,rfl⟩),rfl⟩

/-- A first and a rest edge at rdf:nil coexist in the other model.
A path from their target back to nil is impossible. -/
theorem unclosed :
    let i := OpenList.interp lit
    i.iext (i.iIri rdfFirst) (i.iIri rdfNil) (i.iIri owlThing) ∧
    i.iext (i.iIri rdfRest) (i.iIri rdfNil) (i.iIri owlThing) ∧
    ∀ xs, ¬ IndexedSequence i (i.iIri owlThing) xs := by
  refine ⟨OpenList.first_at_nil lit,OpenList.first_at_nil lit,?_⟩
  intro xs h
  have e := (OpenList.only_nil lit (indexed_iff.mp h)).1
  change cls (M := M) 4 = Model.Expanded.nil at e
  cases e

#print axioms multiple_readings
#print axioms incompatible
#print axioms cannot_close
#print axioms two_positions
#print axioms empty_class_singleton
#print axioms unclosed
end L4Factoidal.OWL.RdfBased.SequenceReadingsTests
