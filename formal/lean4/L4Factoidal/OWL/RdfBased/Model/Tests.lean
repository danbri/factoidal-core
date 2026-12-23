/-
Tests at Definitions 4.3–4.5, under the explicitly supplied example
meanings. Graphs are sets of statements. The same nonempty premise
has a model for either reading and either tuple setting.
-/
import L4Factoidal.OWL.RdfBased.Model.Example
import L4Factoidal.OWL.RdfBased.NegativeInfinity

namespace L4Factoidal.OWL.RdfBased.Model.Toy
open L4Factoidal.RDF Spec2004 RL VocabularyTables

def bare (n : Nat) : Graph2004 :=
  Graph2004.singleton ⟨.iri owlThing,owlTopDataProperty,.plain ⟨spell n,none⟩⟩

def typed (n : Nat) : Graph2004 :=
  Graph2004.singleton ⟨.iri owlThing,owlTopDataProperty,.typed ⟨spell n,xsdString⟩⟩

theorem bare_true (r : Reading) (multiple : Bool) (n : Nat) :
    Spec2004.Satisfies (effective r) assignment (bare n) := by
  have propName : vocab.iri owlTopDataProperty :=
    required.1 _ (by unfold Names.owl; decide +kernel)
  have string : (effective r).plain ⟨spell n,none⟩ := ⟨n,rfl⟩
  unfold bare
  refine ⟨(Vocabulary.covers_singleton _).mpr ⟨thing_name,propName,string⟩,fun _ => nil,?_⟩
  rintro t (eq : t = _)
  subst t
  have ht := tables multiple
  obtain ⟨hp,top⟩ := ht.vocabulary.properties.topDataProperty
  exact ⟨(ht.vocabulary.parts.dataProperty _ hp).1,
    (top _ _).mpr (plain_literal (r := r) ht _ string)⟩

theorem bare_consistent (r : Reading) (multiple : Bool) (n : Nat) :
    Rdf2004.Consistent (spec absolute r) multiple (· = bare n) :=
  ⟨_,_,_,_,_,interpretation r multiple,by rintro _ rfl; exact bare_true r multiple n⟩

/-- The lexical map and extensions are the same for both readings.
The typed term may be missing from V only in the published reading. -/
theorem entails_string_iff (r : Reading) (multiple : Bool) (n : Nat) :
    Rdf2004.Entails (spec absolute r) multiple (· = bare n) (· = typed n) ↔
      r = .corrected := by
  constructor
  · intro entails
    have hit := entails _ _ _ _ _ (interpretation r multiple)
      (by rintro _ rfl; exact bare_true r multiple n) _ rfl
    have covered : (effective r).typed ⟨spell n,xsdString⟩ := (hit.1 _ rfl).2.2
    rcases covered with ⟨_,eq | ne⟩ | bad
    · exact eq
    · exact (ne rfl).elim
    · exact (by decide +kernel : xsdString ≠ owlThing) bad |>.elim
  · intro eq
    exact Rdf2004.plain_entails_string (s := spell n) (x := val .string n)
      eq ((lexical_iff .string _ _).mpr (by simp)) _ _

/-- Here all names of the conclusion are in scope. The conclusion
fails on its property extension, independently of literal coverage. -/
theorem no_self_difference (r : Reading) (multiple : Bool) (n : Nat) :
    ¬ Rdf2004.Entails (spec absolute r) multiple (· = bare n)
      (· = Graph2004.singleton ⟨.iri owlThing,owlDifferentFrom,.iri owlThing⟩) := by
  intro entails
  obtain ⟨_,_,holds⟩ := entails _ _ _ _ _ (interpretation r multiple)
    (by rintro _ rfl; exact bare_true r multiple n) _ rfl
  exact ((tables multiple).relations.differentFrom _ _).mp (holds _ rfl).2 rfl

example (multiple : Bool) :
    ∃ g : Nat → Node, (∀ m n, g m = g n → m = n) ∧
      ∀ n, icext model (g n) (model.iIri owlNegativePropertyAssertion) :=
  (tables multiple).negative_infinite

/-- In this model the new properties have the candidate first and
rest pairs of a singleton list, while the standard list vocabulary
still admits only the empty sequence. -/
theorem collection_control :
    model.iext (prop 25) (cls 14) (cls 4) ∧
    model.iext (prop 26) (cls 14) nil ∧
    ¬ SeqIs model (cls 14) [cls 4] := by
  refine ⟨?_,?_,fun h => List.cons_ne_nil _ _ (only_nil h).2⟩
  all_goals
    rw [prop_edge,ordinary (by decide)]
    unfold Rel
    decide +kernel

#print axioms collection_control
#print axioms bare_consistent
#print axioms entails_string_iff
#print axioms no_self_difference
end L4Factoidal.OWL.RdfBased.Model.Toy
