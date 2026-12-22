/-
Controls for model reconstruction and its vocabulary hypotheses.
The external datatype meanings here are Model.Toy's substitutes.
The tests exercise the RDF 2004 readings and both tuple settings
without assuming existence of a model for the actual XSD meanings.
-/
import L4Factoidal.OWL.RdfBased.Model.NormalForm
import L4Factoidal.OWL.RdfBased.Model.Tests

namespace L4Factoidal.OWL.RdfBased.Model.CompletionTests
open L4Factoidal.RDF Spec2004 RL VocabularyTables

abbrev exampleSpec (r : Reading) := Toy.spec Toy.absolute r

/-! ## Extract a basis and reconstruct the parameters and literal assignment -/

private theorem extracted (r : Reading) (multiple : Bool) :
    Carrier (exampleSpec r) (Toy.effective r).plain multiple model (parameters multiple) Toy.realise :=
  Carrier.extract (Toy.interpretation r multiple) (fun _ h => h)

theorem basis (r : Reading) :
    Basis (exampleSpec r) (Toy.effective r).plain model Toy.realise :=
  Basis.of_carrier (extracted r false)

theorem laws (r : Reading) (multiple : Bool) : (basis r).Laws multiple :=
  Basis.laws_of_carrier (extracted r multiple) no_link

theorem reconstructed (r : Reading) (multiple : Bool) :
    Rdf2004.Interpretation (exampleSpec r) multiple (scope (exampleSpec r) (Toy.effective r).plain)
      (assignment (i := model) (exampleSpec r) Toy.realise)
      ((basis r).parameters multiple) Toy.realise :=
  ((basis r).carrier (laws r multiple)).complete

theorem bare_readable (r : Reading) (n : Nat) :
    Carrier.Readable (exampleSpec r) (Toy.bare n) := by
  rintro _ ⟨t,mem,typed⟩
  change t = _ at mem
  subst t
  contradiction

/-- The reconstructed interpretation satisfies a nonempty graph,
including the denotation of a plain literal supplied by the carrier. -/
theorem reconstructed_bare (r : Reading) (multiple : Bool) (n : Nat) :
    Rdf2004.Satisfies (exampleSpec r) multiple (scope (exampleSpec r) (Toy.effective r).plain)
      (assignment (i := model) (exampleSpec r) Toy.realise)
      ((basis r).parameters multiple) Toy.realise (Toy.bare n) := by
  have sat := Toy.bare_true r multiple n
  exact ⟨reconstructed r multiple,
    (Carrier.satisfies_iff (Toy.interpretation r multiple) (bare_readable r n) sat.1).mp sat⟩

/-! ## A typed conclusion needs vocabulary coverage -/

private theorem entry_string (r : Reading) :
    (exampleSpec r).data.entry xsdString = some (.code .string) :=
  Toy.entry.mpr ⟨by decide +kernel,rfl⟩

private theorem read_string (r : Reading) (n : Nat) :
    (exampleSpec r).data.lexical (.code .string) (Toy.spell n) = some (Toy.val .string n) :=
  (Toy.lexical_iff .string _ _).mpr (by simp)

theorem typed_readable (r : Reading) (n : Nat) :
    Carrier.Readable (exampleSpec r) (Toy.typed n) := by
  rintro t ⟨s,mem,eq⟩
  change s = _ at mem
  subst s
  change Object.typed _ = Object.typed t at eq
  cases eq
  exact ⟨_,_,entry_string r,read_string r n⟩

/-- In every completion the mapped lexical form is in scope, even
under the published reading. The premise and conclusion are distinct
RDF graphs whose object terms have the same denotation. -/
theorem completed_implication (r : Reading) (multiple : Bool) (n : Nat) :
    ∀ P (i : RDF.Interp) (p : Parameters i) (e : Toy.Atom → i.idom),
      Carrier (exampleSpec r) P multiple i p e →
      (∀ g, g = Toy.bare n → Spec2004.Satisfies (scope (exampleSpec r) P)
        (assignment (exampleSpec r) e) g) →
      ∀ h, h = Toy.typed n → Spec2004.Satisfies (scope (exampleSpec r) P)
        (assignment (exampleSpec r) e) h := by
  rintro P i p e frame sat _ rfl
  obtain ⟨names,α,holds⟩ := sat _ rfl
  obtain ⟨sub,pred,plain⟩ := names _ rfl
  have typed : (scope (exampleSpec r) P).typed ⟨Toy.spell n,xsdString⟩ :=
    ⟨_,_,entry_string r,read_string r n⟩
  have eq := frame.complete.string_value (s := Toy.spell n) (x := Toy.val .string n)
    plain typed (read_string r n)
  refine ⟨(Vocabulary.covers_singleton _).mpr ⟨sub,pred,typed⟩,α,?_⟩
  rintro t (mem : t = _)
  subst t
  refine ⟨(holds _ rfl).1,?_⟩
  change i.iext (i.iIri owlTopDataProperty) (i.iIri owlThing)
    ((assignment (i := i) (exampleSpec r) e).typed ⟨Toy.spell n,xsdString⟩)
  rw [eq]
  exact (holds _ rfl).2

/-- Both graphs are readable. Removing Covered from entails_iff
would therefore yield a false entailment for the published reading. -/
theorem published_counterexample (multiple : Bool) (n : Nat) :
    ¬ Rdf2004.Entails (exampleSpec .published) multiple (· = Toy.bare n) (· = Toy.typed n) :=
  fun ent => (by decide : Reading.published ≠ .corrected)
    ((Toy.entails_string_iff .published multiple n).mp ent)

theorem covered_iff (r : Reading) (n : Nat) :
    Carrier.Covered (exampleSpec r) (· = Toy.bare n) (· = Toy.typed n) ↔ r = .corrected := by
  constructor
  · intro covered
    apply (Toy.entails_string_iff r false n).mp
    apply (Carrier.entails_iff (by rintro _ rfl; exact bare_readable r n)
      (by rintro _ rfl; exact typed_readable r n) covered).mpr
    exact completed_implication r false n
  · rintro rfl v _ _ _ coverage src _ rfl
    obtain ⟨sub,pred,_⟩ := src _ rfl _ rfl
    exact (Vocabulary.covers_singleton _).mpr
      ⟨sub,pred,coverage rfl _ _ (entry_string .corrected) _ _ (read_string .corrected n)⟩

/-! ## An ill-typed term can occur in a satisfiable RDF graph -/

def bad : Typed := ⟨"bad",xsdInteger⟩

def illTyped : Graph2004 :=
  .singleton ⟨.iri owlThing,owlTopObjectProperty,.typed bad⟩

theorem unreadable (r : Reading) : ¬ Carrier.Readable (exampleSpec r) illTyped := by
  intro readable
  obtain ⟨d,x,entry,read⟩ := readable bad ⟨_,rfl,rfl⟩
  obtain ⟨_,rfl⟩ := Toy.entry.mp entry
  change Toy.lexical .other "bad" = some x at read
  simp [Toy.lexical] at read

/-- A top object property assertion imposes no literal-value
requirement on the object. The original vocabulary admits this term. -/
theorem ill_typed_consistent (r : Reading) (multiple : Bool) :
    Rdf2004.Consistent (exampleSpec r) multiple (· = illTyped) := by
  have propName : Toy.vocab.iri owlTopObjectProperty :=
    Toy.required.1 _ (by unfold Names.owl; decide +kernel)
  have admitted : (Toy.effective r).typed bad :=
    .inl ⟨by decide +kernel,.inr (by decide +kernel)⟩
  have top := (tables multiple).vocabulary.properties.topObjectProperty
  refine Rdf2004.consistent_singleton.mpr
    ⟨_,_,_,_,_,Toy.interpretation r multiple,
      (Vocabulary.covers_singleton _).mpr ⟨Toy.thing_name,propName,admitted⟩,fun _ => nil,?_⟩
  rintro t (mem : t = _)
  subst t
  exact ⟨top.1,top.2 _ _⟩

/-- The extracted vocabulary excludes this literal before any choice
of property interpretation or blank-node assignment. -/
theorem no_completed_witness (r : Reading) (P : Plain → Prop) {i : RDF.Interp}
    (l : Assignment i) : ¬ Spec2004.Satisfies (scope (exampleSpec r) P) l illTyped :=
  fun sat => unreadable r (Vocabulary.covers_iff.mp sat.1).2.2

#print axioms reconstructed
#print axioms reconstructed_bare
#print axioms completed_implication
#print axioms published_counterexample
#print axioms covered_iff
#print axioms unreadable
#print axioms ill_typed_consistent
#print axioms no_completed_witness
end L4Factoidal.OWL.RdfBased.Model.CompletionTests
