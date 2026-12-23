/-
OWL 2 (2012), Structural Specification §§3.6 and 5.8, Mapping §3,
RDF-Based Semantics Tables 5.2 and 5.11, Conformance §3.1.2.1.

The two semantics can ask different questions about exactly the same
RDF graph. A declaration entailed by the graph need not be present
when mapping that graph to a structural ontology.
-/
import L4Factoidal.OWL.MappingBareAssertion
import L4Factoidal.OWL.DirectChainConclusion
import L4Factoidal.OWL.RdfBased.ChainConclusion
import L4Factoidal.OWL.RdfBased.TestInputs

namespace L4Factoidal.OWL.ChainComparison
open L4Factoidal.RDF Spec2004 Mapping RdfBased Struct Structural
open RdfBased.ChainConclusion

variable {b : BNodeId} {p x z : WfIri}

/-- Representation.
Says: Every statement in the two-triple goal has a shared RDF term.
Does not say: Every 2004 literal admits this projection. -/
theorem projectable (b : BNodeId) (p x z : WfIri) :
    (goal b p x z).Projectable := by
  rintro t (hd | edge)
  · change t = _ at hd
    subst t
    trivial
  · change t = _ at edge
    subst t
    trivial

/-- Equality of sets.
Says: The actual RDF-Based target projects to the whole graph used by
the Direct mapping obstruction, for any choice of the header label.
Does not say: Ignoring an ontology header preserves entailment. -/
theorem same_graph (b : BNodeId) (p x z : WfIri) :
    (goal b p x z).project (projectable b p x z) = BareAssertion.graph b x p z := by
  apply GraphDen.ext
  intro t
  rw [Graph2004.mem_project_iff]
  constructor
  · rintro ⟨u,h,rfl⟩
    rcases h with hd | edge
    · change u = _ at hd
      subst u
      exact .inl rfl
    · change u = _ at edge
      subst u
      exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_,.inl rfl,rfl⟩
    · exact ⟨_,.inr rfl,rfl⟩

/-- Separation.
Says: An explicit declaration fixes mandatory typing of the proposed
structural assertion for an ordinary predicate. The optional named
individual coverage test still fails. Both theories have the same models.
Does not say: The declared theory was read from the original graph. -/
theorem typing {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    (ordinary : BareAssertion.Ordinary p) (x z : WfIri) :
    let P := DS.ChainConclusion.goal p x z
    let Q := DS.ChainConclusion.declared p x z
    DS.Equivalent v P Q ∧ ¬ DL.Typing (image axiomId P) ∧ DL.Typing (image axiomId Q) ∧
      ¬ DL.ConsistentDeclarations (image axiomId Q) := by
  obtain ⟨_,_,_,ann,obj,data⟩ := ordinary
  refine ⟨DS.equivalent_of_logicalIds v (DS.ChainConclusion.same_logical p x z),
    DS.ChainConclusion.untyped obj x z,(DS.ChainConclusion.typing_iff ..).mpr ?_,
    DS.ChainConclusion.missing_individual p x z⟩
  intro k prop builtin
  cases k <;> first | rfl | exact (ann builtin).elim | exact (data builtin).elim | exact False.elim prop

/-- Separation.
Says: For a consistent chain premise the RDF-Based positive test is
valid. The identical target graph cannot be a standalone Direct DL input
for any vocabulary, on either interpretation of Mapping Table 5.
Does not say: Every graph with an ontology header has a model. -/
theorem separation {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
    {g : Graph2004} {h s : Subject} {Id : Type} {d : RdfInput Id}
    (sat : Rdf2004.Consistent D multiple (· = g))
    (header : g ⟨h,rdfType,.iri VocabularyTables.owlOntology⟩)
    (ax : g ⟨.iri p,RL.owlPropertyChainAxiom,resource s⟩)
    (path : Walk g s (.iri x) z) (ordinary : BareAssertion.Ordinary p)
    (read : d.fetch d.start = some ((goal b p x z).project (projectable b p x z))) :
    Rdf2004.ValidReading D multiple .positive (· = g) (· = goal b p x z) ∧
      ∀ r : FirstReading, r.Blocked d := by
  rw [same_graph] at read
  exact ⟨Rdf2004.valid_positive_iff.mpr ⟨(entails D multiple b header ax path).1,sat⟩,
    fun r => BareAssertion.blocked r ordinary read⟩

#print axioms projectable
#print axioms same_graph
#print axioms typing
#print axioms separation
end L4Factoidal.OWL.ChainComparison
