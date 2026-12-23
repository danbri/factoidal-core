/-
OWL 2 Conformance §§2.1–2.2.1. Instantiate the checker contract with
the actual first-order meaning of R. Reading documents, recovering
imports and selecting the datatype meanings remain separate inputs.
-/
import L4Factoidal.OWL.CheckerContract
import L4Factoidal.OWL.RLCanonicalModel
import L4Factoidal.OWL.RLConsistency

namespace L4Factoidal.OWL.RL.FO
open L4Factoidal.RDF Spec2004 Conformance CheckerContract
open RdfBased.Rdf2004 (Specification)

/-- The same rule tables occur in the two Recommendations. The
references that supply external meanings can differ. Only the second
edition is tied here to the 2012 RDF-Based interpretation conditions. -/
structure Context (Doc : Type) where
  facts : OWL2Reference → Doc → OWL2Document
  direct : OWL2Reference → Type
  directRead : ∀ r x, Checker.full.accepts .direct (facts r x) → direct r
  directEntails : ∀ r, direct r → direct r → Prop
  graph : ∀ r x, (facts r x).full → Graph2004
  values : OWL2Reference → Type
  datatypes : ∀ r, Specification (values r)
  valid : ∀ r x h, (graph r x h).Valid (datatypes r).syntaxRules
  firstEntails : ∀ r : OWL2Reference, r.edition = .owl2009 → Graph2004 → Graph2004 → Prop
  multiple : Bool

namespace Context
variable {Doc Resource : Type} (c : Context Doc)

def rdfEntails : OWL2Reference → Graph2004 → Graph2004 → Prop
  | .firstBeforeXSD11 => c.firstEntails .firstBeforeXSD11 rfl
  | .firstAfterXSD11 => c.firstEntails .firstAfterXSD11 rfl
  | .second => fun g h =>
      RdfBased.Rdf2004.Entails (c.datatypes .second) c.multiple (· = g) (· = h)

def theory : Theory Doc where
  facts := c.facts
  Ont r
    | .direct => c.direct r
    | .rdfBased => Graph2004
  denote r
    | .direct => c.directRead r
    | .rdfBased => fun x h => c.graph r x h.1
  entails r
    | .direct => c.directEntails r
    | .rdfBased => c.rdfEntails r
  rules r := fun g h => Consequence (c.datatypes r) g h

def regime (r : OWL2Reference) : CheckerContract.Regime := ⟨r,.rl,.rdfBased⟩

variable (r : OWL2Reference) (q : Doc × Doc)

theorem domain_iff : c.theory.Domain (regime r) q ↔
    (c.facts r q.1).full ∧ (c.facts r q.2).full :=
  c.theory.rdf_domain (regime r) q rfl

theorem holds_iff (h : c.theory.Domain (regime r) q) :
    c.theory.Holds (regime r) q h ↔
    c.rdfEntails r (c.graph r q.1 h.1.1) (c.graph r q.2 h.2.1) := Iff.rfl

theorem derivable_iff (h : c.theory.Domain (regime r) q) :
    c.theory.Derivable (regime r) q h ↔
    (canonical (c.datatypes r) (c.graph r q.1 h.1.1)).Satisfies (c.graph r q.2 h.2.1) :=
  canonical.consequence_iff

/-- A countermodel to the rule theory permits Unknown under this
recommendation. It supplies no evidence for a False answer. -/
theorem unknown_iff (h : c.theory.Domain (regime r) q) :
    Checker.rl.meetsShould .rdfBased (c.theory.Derivable (regime r) q h) .unknown ↔
    ∃ (D : Type) (m : Model D), Rules (c.datatypes r) m ∧
      m.Satisfies (c.graph r q.1 h.1.1) ∧ ¬ m.Satisfies (c.graph r q.2 h.2.1) := by
  rw [unknown_meetsShould_iff]
  simp only [true_and]
  change ¬ Consequence (c.datatypes r) (c.graph r q.1 h.1.1) (c.graph r q.2 h.2.1) ↔ _
  rw [countermodel_iff]
  simp [published]

variable {c r} {b : Behaviour Doc Resource} {sufficient : Doc × Doc → Resource → Prop}
  {e : Run Doc Resource}

/-- A Boolean under the 2012 regime is judged by Definition 4.5,
even when considering a checker for the RL profile. -/
theorem boolean (must : Must c.theory (regime .second) b)
    (possible : b.possible e) (h : c.theory.Domain (regime .second) e.input)
    {v : Bool} (answer : e.answer = some (.definite v)) :
    v = true ↔ RdfBased.Rdf2004.Entails (c.datatypes .second) c.multiple
      (· = c.graph .second e.input.1 h.1.1) (· = c.graph .second e.input.2 h.2.1) := by
  have ok := ((must e possible).2 h _ answer).2
  cases v with
  | true => exact ⟨fun _ => ok.1 rfl,fun _ => rfl⟩
  | false => exact ⟨by nofun,fun ent => (ok.2 rfl ent).elim⟩

theorem decides (term : Terminating c.theory (regime r) b sufficient)
    (should : Should c.theory (regime r) b) (run : Eligible c.theory (regime r) b sufficient e)
    (h : c.theory.Domain (regime r) e.input)
    (sat : (canonical (c.datatypes r) (c.graph r e.input.1 h.1.1)).Satisfies
      (c.graph r e.input.2 h.2.1)) : ∃ v, e.answer = some (.definite v) :=
  term.decides should run h ((c.derivable_iff r e.input h).mpr sat)

#print axioms domain_iff
#print axioms holds_iff
#print axioms derivable_iff
#print axioms unknown_iff
#print axioms boolean
#print axioms decides
end Context

namespace EmptyModel
open L4Factoidal.RDFS (rdfProperty)

/-- A concrete distinction between the two §2.2.1 obligations.
The RDF axiom holds by Definition 4.5, with either tuple setting,
even though no first-order consequence of R alone requires it. -/
theorem separates {A : Type} (d : Specification A) (multiple : Bool) :
    RdfBased.Rdf2004.Entails d multiple (· = empty) (· = rdfAxiom) ∧
    ¬ Consequence d empty rdfAxiom := by
  refine ⟨?_,not_consequence d⟩
  rintro v i l p e sem _ _ rfl
  have rdf := sem.rdf.toRdfs.toRdf
  have u := rdf.names rdfType (.inl (by decide))
  have property := rdf.names rdfProperty (.inl (by decide))
  refine ⟨(Vocabulary.covers_singleton _).mpr ⟨u,u,property⟩,fun _ => i.idomWit,?_⟩
  intro t ht
  cases (show t = (⟨.iri rdfType,rdfType,.iri rdfProperty⟩ : Statement) from ht)
  obtain ⟨_,all⟩ := rdf.axioms
  have edge : TypeOf i (i.iIri rdfType) rdfProperty :=
    all _ ((mem_rdfAxioms rdfType rdfType rdfProperty).mpr (.inl (by decide)))
  exact ⟨edge,edge⟩

theorem unknown_but_not_false {A : Type} (d : Specification A) (multiple : Bool) :
    Checker.rl.meetsShould .rdfBased (Consequence d empty rdfAxiom) .unknown ∧
    ¬ Answer.meetsMust (RdfBased.Rdf2004.Entails d multiple (· = empty) (· = rdfAxiom))
      none (.definite false) :=
  ⟨fun proof => ((separates d multiple).2 proof).elim,
    fun ok => ok.2.2 rfl (separates d multiple).1⟩

#print axioms separates
#print axioms unknown_but_not_false
end EmptyModel
end L4Factoidal.OWL.RL.FO
