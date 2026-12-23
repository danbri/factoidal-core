/-
RDF Semantics (2004), §§1.4–1.5 and §7.4, rules xsd 1a and 1b.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#xsdstringlitnote
OWL 2 RDF-Based Semantics (2012), Definition 4.5 and Table 5.3.

Section 7 is informative. We characterise exactly when each direction
of the indicated substitution is valid in an interpretation. Requiring
these additional vocabulary closures is separate from choosing the
published or corrected D-interpretation conditions.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.StringCoverage
open L4Factoidal.RDF Spec2004 RL VocabularyTables

inductive Rule
  | xsd1a
  | xsd1b
  deriving DecidableEq

def Rule.source (rule : Rule) (s : String) : Object :=
  match rule with
  | .xsd1a => .plain ⟨s,none⟩
  | .xsd1b => .typed ⟨s,xsdString⟩

def Rule.target (rule : Rule) (s : String) : Object :=
  match rule with
  | .xsd1a => .typed ⟨s,xsdString⟩
  | .xsd1b => .plain ⟨s,none⟩

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
  {i : RDF.Interp} {v : Vocabulary} {l : Assignment i} {p : Parameters i}
  {embed : A → i.idom} {s : String} {x : A}

def ClosedAt (v : Vocabulary) (rule : Rule) (s : String) : Prop :=
  v.CoversObject (rule.source s) → v.CoversObject (rule.target s)

/-- Extra coverage only for strings in the lexical space. -/
def Closed (D : Rdf2004.Specification A) (v : Vocabulary) (rule : Rule) : Prop :=
  ∀ s x, (D.ref.meaning xsdString).lexical s = some x → ClosedAt v rule s

def SoundAt (v : Vocabulary) (l : Assignment i) (rule : Rule) (s : String) : Prop :=
  ∀ a r, Spec2004.Satisfies v l (Graph2004.singleton ⟨a,r,rule.source s⟩) →
    Spec2004.Satisfies v l (Graph2004.singleton ⟨a,r,rule.target s⟩)

variable (sem : Rdf2004.Interpretation D multiple v l p embed)
include sem

private theorem sameValue (read : (D.ref.meaning xsdString).lexical s = some x)
    (rule : Rule) (left : v.CoversObject (rule.source s)) (right : v.CoversObject (rule.target s))
    (a : BnodeAssignment i.idom) : l.object a (rule.source s) = l.object a (rule.target s) := by
  cases rule with
  | xsd1a => exact (sem.string_value left right read).symm
  | xsd1b => exact sem.string_value right left read

/-- A universal property witnesses any missing target name. No
assumption about application-specific facts or predicates is needed. -/
theorem sound_iff (read : (D.ref.meaning xsdString).lexical s = some x) (rule : Rule) :
    SoundAt v l rule s ↔ ClosedAt v rule s := by
  constructor
  · intro sound src
    have name : v.iri owlTopObjectProperty := sem.names.1 _ (by unfold Names.owl; decide +kernel)
    have srcGraph : Spec2004.Satisfies v l
        (Graph2004.singleton ⟨.iri owlTopObjectProperty,owlTopObjectProperty,rule.source s⟩) := by
      refine ⟨(Vocabulary.covers_singleton _).mpr ⟨name,name,src⟩,fun _ => i.idomWit,?_⟩
      rintro _ rfl
      have edge := sem.tables.vocabulary.properties.topObjectProperty.2
      exact ⟨sem.tables.vocabulary.properties.topObjectProperty.1,edge _ _⟩
    exact ((sound _ _ srcGraph).1 _ rfl).2.2
  · rintro close a r ⟨names,b,holds⟩
    obtain ⟨ha,hr,src⟩ := names _ rfl
    have dst := close src
    refine ⟨(Vocabulary.covers_singleton _).mpr ⟨ha,hr,dst⟩,b,?_⟩
    rintro _ rfl
    refine ⟨(holds _ rfl).1,?_⟩
    change i.iext (i.iIri r) (denotSubject i b a) (l.object b (rule.target s))
    rw [← sameValue sem read rule src dst b]
    exact (holds _ rfl).2

theorem corrected (h : D.reading = .corrected) : Closed D v .xsd1a := by
  intro t y read _
  obtain ⟨_,entry,_,lex⟩ := D.standard_entry xsdString (by decide)
  exact sem.coverage h _ _ entry t y ((lex t).trans read)

omit sem in
/-- Restrict the vocabulary quantifier explicitly, leaving ordinary
Rdf2004.Entails unchanged. Both xsd 1a and xsd 1b are conditional
here. For xsd 1a the erratum already supplies the extra hypothesis. -/
theorem under_closure (read : (D.ref.meaning xsdString).lexical s = some x)
    (rule : Rule) (a : Subject) (r : WfIri) :
    ∀ v (i : RDF.Interp) (l : Assignment i) p embed,
      Rdf2004.Interpretation D multiple v l p embed → Closed D v rule →
      Spec2004.Satisfies v l (Graph2004.singleton ⟨a,r,rule.source s⟩) →
      Spec2004.Satisfies v l (Graph2004.singleton ⟨a,r,rule.target s⟩) :=
  fun _ _ _ _ _ model extra => (sound_iff model read rule).mpr (extra s x read) a r

#print axioms sound_iff
#print axioms corrected
#print axioms under_closure
end L4Factoidal.OWL.RdfBased.StringCoverage
