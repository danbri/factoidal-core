/-
OWL 2 Conformance, Second Edition §§2.1, 3.1.1.1 and 3.2.1–7.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

A test concerns all its normative input documents, including any
conclusion or non-conclusion. Profile labels and the facts they assert
are different relations. An auxiliary import is resolved through the
family of its importer. It is not a further input merely by being imported.
-/
import L4Factoidal.OWL.ProfileConditions
import L4Factoidal.OWL.PrefixSpec

namespace L4Factoidal.OWL.Profiles.Identification
open Struct FS.Prefix

/-- The three values of test:normativeSyntax in §3.2.3. -/
inductive Syntax where
  | rdfXml | functional | owlXml
  deriving DecidableEq

/-- Unqualified inputOntology occurs on purely syntactic tests. -/
inductive Purpose where
  | input | premise | conclusion | nonConclusion
  deriving DecidableEq

/-- Serialisation-specific judgements from §2.1.1. For RDF/XML,
mapping is the reverse mapping from graphs to structural objects.
For functional syntax, grammar includes every requirement other than
the explicit §3.7 header conditions checked below. -/
inductive Form where
  | rdfXml (rdfDocument mapping : Prop)
  | functional (declarations : List Declaration) (grammar : Prop)
  | owlXml (schemaValid : Prop)

def Form.kind : Form → Syntax
  | .rdfXml .. => .rdfXml
  | .functional .. => .functional
  | .owlXml .. => .owlXml

def Form.ValidForDL (iri : String → Prop) : Form → Prop
  | .rdfXml rdf mapping => rdf ∧ mapping
  | .functional ds grammar => Valid iri ds ∧ grammar
  | .owlXml schema => schema

/-- A designated root for each input, meaningful only if canonical
parsing yields that root. Different serialisations can have distinct
roots. No validity facts are obtained by selecting a root. -/
structure Input (Id : Type) where
  purpose : Purpose
  form : Form
  root : Id
  canonical : Prop

variable {Id V : Type} (iri : String → Prop) (F : DL.Family Id)
  (standard : DS.DatatypeMap V) (p : Profile)

def Input.Readable (d : Input Id) : Prop := d.form.ValidForDL iri ∧ d.canonical

def Input.InDL (d : Input Id) : Prop :=
  d.Readable iri ∧ F.Conditions standard d.root

def Input.InProfile (d : Input Id) : Prop :=
  d.Readable iri ∧ p.Conditions F standard d.root

theorem rdfXml_iff (purpose : Purpose) (root : Id) (rdf mapping canonical : Prop) :
    Input.InProfile iri F standard p ⟨purpose, .rdfXml rdf mapping, root, canonical⟩ ↔
      (document F standard root rdf (mapping ∧ canonical)).inLanguage p.language := by
  rw [inLanguage_iff]
  simp only [Input.InProfile, Input.Readable, Form.ValidForDL, and_assoc]

theorem functional_iff (purpose : Purpose) (root : Id) (ds : List Declaration)
    (grammar canonical : Prop) :
    Input.InProfile iri F standard p ⟨purpose, .functional ds grammar, root, canonical⟩ ↔
      Valid iri ds ∧ grammar ∧ canonical ∧ p.Conditions F standard root := by
  simp only [Input.InProfile, Input.Readable, Form.ValidForDL, and_assoc]

theorem owlXml_iff (purpose : Purpose) (root : Id) (schema canonical : Prop) :
    Input.InProfile iri F standard p ⟨purpose, .owlXml schema, root, canonical⟩ ↔
      schema ∧ canonical ∧ p.Conditions F standard root := by
  simp only [Input.InProfile, Input.Readable, Form.ValidForDL, and_assoc]

structure Test (Id : Type) where
  supplied : Input Id → Prop
  normative : Syntax → Prop

namespace Test

variable (t : Test Id)

def Required (d : Input Id) : Prop := t.supplied d ∧ t.normative d.form.kind

/-- §3.1.1.1 requires input. A test without a normative input yields
no identification question, even if redundant forms were provided. -/
def Applicable : Prop := ∃ d, t.Required d

def Roots (r : Id) : Prop := ∃ d, t.Required d ∧ d.root = r

def InProfile : Prop := ∀ d, t.Required d → d.InProfile iri F standard p

theorem inProfile_iff :
    t.InProfile iri F standard p ↔
      (∀ d, t.Required d → d.Readable iri) ∧ p.Inputs F standard t.Roots := by
  constructor
  · intro h
    refine ⟨fun d hd => (h d hd).1, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact (h d hd).2
  · exact fun h d hd => ⟨h.1 d hd, h.2 d.root ⟨d, hd, rfl⟩⟩

theorem profile_implies_dl (h : t.InProfile iri F standard p) :
    ∀ d, t.Required d → d.InDL iri F standard :=
  fun d hd => ⟨(h d hd).1, (h d hd).2.dl⟩

/-- One failing required document refutes the joint claim, including
when another serialisation of the same root succeeds. -/
theorem out_iff :
    ¬ t.InProfile iri F standard p ↔
      ∃ d, t.Required d ∧ ¬ d.InProfile iri F standard p := by
  rw [InProfile, Classical.not_forall]
  simp only [Classical.not_imp]

end Test

/-- Positive and negative property assertions are explicit facts in
§3.2.6. Absence of one cannot stand for the presence of the other. -/
structure Labels where
  positive : Profile → Prop
  negative : Profile → Prop

def Labels.Expected (l : Labels) (p : Profile) : Bool → Prop
  | true => l.positive p ∧ ¬ l.negative p
  | false => l.negative p ∧ ¬ l.positive p

theorem Labels.unique (l : Labels) {a b : Bool}
    (ha : l.Expected p a) (hb : l.Expected p b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim (ha.2 hb.1)

theorem Labels.no_expectation (l : Labels) :
    (¬ ∃ b, l.Expected p b) ↔ (l.positive p ↔ l.negative p) := by
  simp only [Bool.exists_bool, Expected]
  exact ⟨fun h => ⟨fun pos => Classical.byContradiction fun neg => h (.inr ⟨pos, neg⟩),
                   fun neg => Classical.byContradiction fun pos => h (.inl ⟨neg, pos⟩)⟩,
    fun h => fun
      | .inl nh => nh.2 (h.mpr nh.1)
      | .inr ph => ph.2 (h.mp ph.1)⟩

/-- Validity of one advertised identification result. The label
constrains the claim, never the definition of membership. -/
def Accurate (t : Test Id) (l : Labels) (b : Bool) : Prop :=
  t.Applicable ∧ l.Expected p b ∧ (b = true ↔ t.InProfile iri F standard p)

theorem accurate_negative_iff (t : Test Id) (l : Labels) :
    Accurate iri F standard p t l false ↔ l.Expected p false ∧
      ∃ d, t.Required d ∧ ¬ d.InProfile iri F standard p := by
  simp only [Accurate, Bool.false_eq_true, false_iff, Test.out_iff]
  exact ⟨And.right, fun h => ⟨⟨h.2.choose, h.2.choose_spec.1⟩, h⟩⟩

#print axioms rdfXml_iff
#print axioms Test.inProfile_iff
#print axioms Test.profile_implies_dl
#print axioms Labels.no_expectation
#print axioms accurate_negative_iff

end L4Factoidal.OWL.Profiles.Identification
