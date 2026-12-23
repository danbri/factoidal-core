/-
OWL 2 Structural Specification §3.6, Direct Semantics §§2.4–2.5 and
Conformance §3.1.2, Second Edition. Relate an explicit RDF/XML
reading to the axiom closure used for each role of a Direct DL test.
This is a relation on proposed readings, with no choice of a parser,
retrieval strategy or preferred reading of Mapping Table 5.
-/
import L4Factoidal.OWL.MappingFirstDL
import L4Factoidal.OWL.DirectVocabularyExtension

namespace L4Factoidal.OWL.Mapping.FirstReading
open L4Factoidal.RDF Struct Conformance Profiles.Identification

variable {Id V : Type} {D : DS.DatatypeMap V} {r : FirstReading}
    {d : RdfInput Id} {v : DS.Vocabulary D} {O : DS.Ontology}

/-- The same family supplies the CP 6 conditions and the full
set of axioms passed to Direct Semantics. Syntax and coverage of
the logical vocabulary are independent obligations. -/
def DLInput (r : FirstReading) (d : RdfInput Id) (v : DS.Vocabulary D)
    (O : DS.Ontology) : Prop :=
  d.xml ∧ DS.VocabularyExtension.Scoped v O ∧
    r.admits d (fun S root => S.Conditions D root ∧ S.axiomSet root = O)

theorem DLInput.dl (h : r.DLInput d v O) : (r.document d D).inLanguage .dl := by
  obtain ⟨syntaxOk,_,F,root,S,res,pop,link,valid,_⟩ := h
  exact ⟨syntaxOk,F,root,S,res,pop,link,valid⟩

theorem AdmitsSource.input {s : DL.Source} (h : r.AdmitsSource d D s)
    (syntaxOk : d.xml) (scope : DS.VocabularyExtension.Scoped v s.axioms) :
    r.DLInput d v s.axioms := by
  obtain ⟨F,root,S,res,pop,link,valid,_,eq⟩ := h
  exact ⟨syntaxOk,scope,F,root,S,res,pop,link,valid,eq⟩

/-- Agreement concerns all possible populations for the given
retrieval, including the case where neither has a population. -/
theorem dlInput_iff (same : r.Agrees d) :
    r.DLInput d v O ↔ DLInput .iriOrBlank d v O := by
  have base : Agrees .iriOrBlank d := fun F root doc => populated_iriOrBlank F d.start root doc
  simp only [DLInput,admits_iff r d same,admits_iff .iriOrBlank d base]

variable {I : Purpose → Type} {docs : ∀ role, RdfInput (I role)}
    {t : Task} {input : Purpose → DS.Ontology}

/-- Each required theory is the axiom set of a scoped DL family on
the retrieval for that role. Unused roles carry no obligations. -/
def Question (r : FirstReading) (v : DS.Vocabulary D) (t : Task)
    (docs : ∀ role, RdfInput (I role)) (O : Purpose → DS.Ontology) : Prop :=
  ∀ role, t.uses role → r.DLInput (docs role) v (O role)

/-- One normative RDF/XML form and a specified reading of its required
documents. Each role has its own retrieval context and closure.
The task uses one vocabulary and one datatype map throughout. -/
def DLTask (r : FirstReading) (v : DS.Vocabulary D) (t : Task)
    (docs : ∀ role, RdfInput (I role)) (input : Purpose → DS.Ontology) : Prop :=
  r.Question v t docs input ∧ Task.ValidReading v t input

theorem dlTask_iff (same : ∀ role, t.uses role → r.Agrees (docs role)) :
    r.DLTask v t docs input ↔ DLTask .iriOrBlank v t docs input := by
  exact and_congr (forall_congr' fun role =>
    forall_congr' fun used => dlInput_iff (same role used)) Iff.rfl

/-- For a different proposed closure a logical comparison transports
only semantic validity. The target must separately meet the syntax,
population, scope and DL restrictions for every required role. -/
theorem DLTask.of_logicalIds {J : Purpose → Type} {other : ∀ role, RdfInput (J role)}
    {r' : FirstReading} {output : Purpose → DS.Ontology}
    (h : r.DLTask v t docs input)
    (target : ∀ role, t.uses role → r'.DLInput (other role) v (output role))
    (eq : ∀ role, t.uses role → DS.logicalIds (input role) = DS.logicalIds (output role)) :
    r'.DLTask v t other output :=
  ⟨target,(Task.validReading_congr v t eq).mp h.2⟩

#print axioms DLInput.dl
#print axioms AdmitsSource.input
#print axioms dlInput_iff
#print axioms dlTask_iff
#print axioms DLTask.of_logicalIds
end L4Factoidal.OWL.Mapping.FirstReading
