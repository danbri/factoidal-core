/-
Limits of the earlier condition bundle, compared with RDF Semantics
(10 February 2004) §1.4 and OWL 2 RDF-Based Semantics (11 December
2012) §§4.2–4.3 and Table 5.2.

The first comparison isolates vocabulary coverage using only URI
references. The second concerns the external datatype meanings in
the example parameters. Neither example changes the specification.
-/
import L4Factoidal.OWL.RdfBased.Spec
import L4Factoidal.OWL.RdfBased.Model.Example

namespace L4Factoidal.OWL.RdfBased.Legacy
open L4Factoidal.RDF Spec2004 RL Model

/-! ## Universal class and the scope of a name -/

/-- In the list-based judgement every IRI has a denotation. -/
theorem universal (u : WfIri) :
    RbEntails [] [⟨.iri u,rdfType,.iri owlThing⟩] := by
  rintro i hc ⟨a,_⟩
  refine ⟨a,fun t ht => ?_⟩
  obtain rfl := List.mem_singleton.mp ht
  exact hc.universal owlThing (List.mem_cons_self ..) (i.iIri u)

def assertion (u : WfIri) : Graph2004 :=
  Graph2004.singleton ⟨.iri u,rdfType,.iri owlThing⟩

/-- The precise scope condition for this assertion, for any choice
of external meanings. The two vocabulary names are mandatory. -/
theorem assertion_iff {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
    {v : Vocabulary} {i : RDF.Interp} {l : Assignment i} {p : Parameters i}
    {embed : A → i.idom} (sem : Rdf2004.Interpretation D multiple v l p embed) (u : WfIri) :
    Spec2004.Satisfies v l (assertion u) ↔ v.iri u := by
  constructor
  · exact fun sat => (sat.1 _ rfl).1
  · intro hu
    have pred : v.iri rdfType := sem.rdf.names _ (.inl (List.mem_cons_self ..))
    have obj : v.iri owlThing := sem.names.1 _ (by unfold Names.owl; decide +kernel)
    refine ⟨(Vocabulary.covers_singleton _).mpr ⟨hu,pred,obj⟩,fun _ => i.idomWit,?_⟩
    rintro t (eq : t = ⟨.iri u,rdfType,.iri owlThing⟩)
    subst t
    have edge := sem.tables.vocabulary.classes.thing.2 (i.iIri u)
    exact ⟨sem.rdf.properties _ _ _ edge,edge⟩

/-- A valid absolute IRI outside the built-in vocabulary. -/
def fresh : WfIri := ⟨"http://www.w3.org/TR/",rfl⟩

theorem fresh_reference (r : Reading) :
    (Toy.spec Toy.absolute r).syntaxRules.Reference fresh := by
  constructor
  · decide +kernel
  · change Toy.absolute fresh
    unfold Toy.absolute
    decide +kernel

theorem assertion_valid (r : Reading) :
    (assertion fresh).Valid (Toy.spec Toy.absolute r).syntaxRules := by
  have fixed := Toy.effective_valid r
  have pred : (Toy.effective r).iri rdfType := Toy.rdfNames _ (.inl (List.mem_cons_self ..))
  refine ⟨?_,?_,?_⟩
  · rintro u ⟨t,(eq : t = ⟨.iri fresh,rdfType,.iri owlThing⟩),used⟩
    subst t
    rcases used with h | h | h
    · exact Subject.iri.inj h ▸ fresh_reference r
    · exact h ▸ fixed.1 _ pred
    · exact Object.iri.inj h ▸ fixed.1 _ Toy.thing_name
  · rintro _ ⟨t,(eq : t = ⟨.iri fresh,rdfType,.iri owlThing⟩),h⟩
    subst t
    cases h
  · rintro _ ⟨t,(eq : t = ⟨.iri fresh,rdfType,.iri owlThing⟩),h⟩
    subst t
    cases h

theorem absent (r : Reading) : ¬ (Toy.effective r).iri fresh := by
  change ¬ ((fresh ∈ Spec2004.rdfNames ∨ IsRdfMemberIri fresh) ∨
    fresh ∈ rdfsNames ∨ fresh ∈ Names.owlNames ∨ fresh ∈ VocabularyTables.datatypeNames ∨
    fresh ∈ VocabularyTables.facetNames)
  rw [← memberDigits_isSome_iff]
  decide +kernel

/-- An empty graph is true in the example interpretation. Its
vocabulary omits the subject even though the conclusion is valid
abstract syntax. This works for both readings and tuple modes. -/
theorem scope_gap (r : Reading) (multiple : Bool) :
    RbEntails [] [⟨.iri fresh,rdfType,.iri owlThing⟩] ∧
    (assertion fresh).Valid (Toy.spec Toy.absolute r).syntaxRules ∧
    ¬ Rdf2004.Entails (Toy.spec Toy.absolute r) multiple
      (· = (fun _ => False)) (· = assertion fresh) := by
  refine ⟨universal fresh,assertion_valid r,?_⟩
  intro ent
  have sem := Toy.interpretation r multiple
  have sat := ent _ _ _ _ _ sem (by rintro _ rfl; exact Spec2004.empty _ _) _ rfl
  exact absent r ((assertion_iff sem fresh).mp sat)

/-! ## Dependence on datatype meanings -/

private theorem common (u : WfIri) (hu : u ∈ VocabularyTables.datatypeNames)
    (other : Toy.key u = .other) :
    icext model (Node.number 0) (model.iIri u) := by
  apply (Toy.extension u hu _).mpr
  rw [other]
  exact ⟨.number 0,⟨0,rfl⟩,rfl⟩

/-- The legacy bundle assumes specific XSD disjointness facts.
The example parameters deliberately let xsd:boolean and xsd:integer
share a value space. This refutes an implication for *arbitrary*
external meanings. The actual XSD value spaces are disjoint. -/
theorem datatype_gap : ¬ RdfBasedConditions model := by
  intro hc
  apply hc.disjointDatatypes xsdBoolean xsdInteger (by decide +kernel) (Node.number 0)
  exact ⟨common _ (by decide +kernel) (by decide +kernel),
    common _ (by decide +kernel) (by decide +kernel)⟩

theorem interpretation_outside_bundle (r : Reading) (multiple : Bool) :
    Rdf2004.Interpretation (Toy.spec Toy.absolute r) multiple (Toy.effective r)
      Toy.assignment (parameters multiple) Toy.realise ∧ ¬ RdfBasedConditions model :=
  ⟨Toy.interpretation r multiple,datatype_gap⟩

#print axioms assertion_iff
#print axioms scope_gap
#print axioms datatype_gap
#print axioms interpretation_outside_bundle
end L4Factoidal.OWL.RdfBased.Legacy
