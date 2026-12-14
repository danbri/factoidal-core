/-
OWL 2 Conformance (2012), §§2.1–2.2.1, Structural Specification §3.6.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

RDF/XML input with an all-RDF import closure. Fix document identity
and augmented retrieval before asking about language membership.
The RDF/XML judgement, faithful parsing of retrieved graphs, source
grammar and the reference datatype interpretation are premises. The
formalised mapping and structural conditions remain separate from
computability, tool limits and any individual parser's choices.
-/
import L4Factoidal.OWL.MappingFamilySemantics

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct Struct.Structural Struct.Imports Conformance Profiles

/-- A snapshot of the external facts for one RDF/XML input. Access
IRIs resolving to the same document must agree on its graph in a
successful mapping. The root syntax fact does not require retrieval
of any import. -/
structure RdfInput (Id : Type) where
  xml : Prop
  start : WfIri
  resolve : WfIri → Option Id
  fetch : WfIri → Option GraphDen

namespace RdfInput
variable {Id V : Type} (d : RdfInput Id) (standard : DS.DatatypeMap V)

/-- Existential over mapping derivations, with no preferred reader,
axiom enumeration or ordering of include steps. The same witness has
to meet every condition in the requested judgement. -/
def admits (condition : DL.Family Id → Id → Prop) : Prop :=
  ∃ (F : Index Id) (root : Id) (doc : Id → StructuralOntology) (S : DL.Family Id),
    F.resolve = d.resolve ∧ F.Linked d.fetch d.start root doc S ∧ condition S root

def dlStructure := d.admits (fun S root => S.Conditions standard root)
def profileStructure (p : Profile) := d.admits (fun S root => p.Conditions S standard root)

/-- §2.1. Even an input for which canonical parsing is impossible
can satisfy the OWL 2 Full syntax condition. -/
def document : OWL2Document where
  full := d.xml
  dlRestrictions := d.dlStructure standard
  elRestrictions := d.profileStructure standard .el
  qlRestrictions := d.profileStructure standard .ql
  rlRestrictions := d.profileStructure standard .rl

theorem full_iff : (d.document standard).inLanguage .full ↔ d.xml := Iff.rfl

theorem dl_iff : (d.document standard).inLanguage .dl ↔ d.xml ∧ d.dlStructure standard := Iff.rfl

theorem profile_dl (p : Profile) (h : d.profileStructure standard p) : d.dlStructure standard := by
  obtain ⟨F,root,doc,S,res,linked,valid⟩ := h
  exact ⟨F,root,doc,S,res,linked,valid.dl⟩

theorem profile_iff (p : Profile) :
    (d.document standard).inLanguage p.language ↔ d.xml ∧ d.profileStructure standard p := by
  have both : d.xml ∧ d.dlStructure standard ∧ d.profileStructure standard p ↔ d.xml ∧ d.profileStructure standard p :=
    ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,d.profile_dl standard p h.2,h.2⟩⟩
  cases p <;> exact both

/-- Criteria for the canonical mapping and DL part of the judgement.
Check each reachable source and that source's own axiom closure,
including those strictly inside a cycle. CP 3.1 declaration typing
already follows from successful population. -/
theorem restrictions_iff :
    d.dlStructure standard ↔
      ∃ (F : Index Id) (root : Id) (doc : Id → StructuralOntology) (S : DL.Family Id),
        F.resolve = d.resolve ∧ F.Linked d.fetch d.start root doc S ∧
        standard.names = DL.StandardDatatype ∧
        ∀ o, Closure F.edge root o →
          DL.SourceConditions standard (S.doc o) ∧ DL.ClosureConditions (S.identities o) := by
  constructor
  · rintro ⟨F,r,doc,S,res,link,valid⟩
    exact ⟨F,r,doc,S,res,link,(link.dl_iff standard).mp valid⟩
  · rintro ⟨F,r,doc,S,res,link,valid⟩
    exact ⟨F,r,doc,S,res,link,(link.dl_iff standard).mpr valid⟩

/-- §2.2.1 specifies the input class for each checker. Direct
Semantics always requires a structural ontology satisfying the DL
conditions. The RL checker has the same input class as Full. -/
theorem checker_iff (c : Checker) (s : Semantics) :
    c.accepts s (d.document standard) ↔ d.xml ∧
      match c with
      | .full | .rl => s = .direct → d.dlStructure standard
      | .dl => d.dlStructure standard
      | .el => d.profileStructure standard .el
      | .ql => d.profileStructure standard .ql := by
  cases c <;> simp only [Checker.accepts,Checker.input,document,OWL2Document.inLanguage]
  all_goals first
    | exact ⟨fun h => ⟨h.1,fun he => (h.2 he).2⟩,fun h => ⟨h.1,fun he => ⟨h.1,h.2 he⟩⟩⟩
    | exact ⟨fun h => h.1,fun h => ⟨h,fun _ => h⟩⟩
    | exact ⟨fun h => ⟨h.1.1,h.1.2.2⟩,fun h => by
        have dl := d.profile_dl standard _ h.2
        exact ⟨⟨h.1,dl,h.2⟩,fun _ => ⟨h.1,dl⟩⟩⟩

/-- A missing starting document prevents every mapping. Failure of a
particular mapping algorithm would be insufficient to deduce this. -/
theorem unresolved (h : d.resolve d.start = none) (P : DL.Family Id → Id → Prop) :
    ¬ d.admits P := by
  rintro ⟨F,root,_,_,eq,link,_⟩
  have start := link.mapping.entry
  rw [eq,h] at start
  contradiction

/-- The RL checker can receive RDF/XML for RDF-Based Semantics
without any evidence of a structural ontology or RL membership. -/
theorem rl_rdf_iff :
    Checker.rl.accepts .rdfBased (d.document standard) ↔ d.xml := by
  simp [checker_iff]

theorem rl_direct_iff :
    Checker.rl.accepts .direct (d.document standard) ↔ (d.document standard).inLanguage .dl := by
  simp [checker_iff,dl_iff]

#print axioms restrictions_iff
#print axioms profile_iff
#print axioms checker_iff
#print axioms unresolved

end RdfInput
end L4Factoidal.OWL.Mapping
