/-
OWL 2 Direct Semantics (2012), §§2.1, 2.2.1, 2.2.3, 2.3.6 and 2.5.
OWL 2 RDF-Based Semantics (2012), §§4.2–4.4 and Tables 5.4, 5.6 and 5.8.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Use the recovered RDF/XML premises of WebOnt-miscellaneous-102 and
-103 from third_party/testing/owl/all.rdf. The existential role
is p in 102 and q in 103. Distinct names may denote one property.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.CorrespondenceTests
import L4Factoidal.OWL.CorrespondenceVocabulary
import L4Factoidal.OWL.NominalWitnessTests
import L4Factoidal.OWL.CorrespondenceReduct
import L4Factoidal.OWL.RdfBased.LinkedListCheckTests

namespace L4Factoidal.OWL.Correspondence.ModelTests
open L4Factoidal.RDF Struct RdfBased
open LinkedListCheck.Tests (ref premise shape checks)
open SharedRestrictionCheck (graph2004 resourceOnly compatible_resource project_resource)

def assertion (doc second : String) : Axiom :=
  let x := ref doc
  .classAssertion [] (.intersection [
    .allValuesFrom (.prop (x "p")) (.cls (x "a")),
    .someValuesFrom (.prop (x second)) (.cls (x "s"))]) (.named (x "i"))

section
variable {V : Type} {D : DS.DatatypeMap V} {multiple : Bool}
    (S : DirectReference.Source D) (r : Spec2004.Reading)
    (xml : DS.XmlLiteral.Laws S.xmlSyntax (S.excluded r) D)
    (voc : DS.Vocabulary D) {doc second : String}

/-- Transfer of the asserted membership.
Says: the same resource interpreting i satisfies the two restrictions
in the reduct, for every assignment witnessing this graph.
Does not say: the restriction nodes denote distinct classes. -/
theorem paired_assertion {i : RDF.Interp} {v : Spec2004.Vocabulary}
    {l : Spec2004.Assignment i} {params : Parameters i} {embed : V → i.idom}
    (sem : Rdf2004.Interpretation (DirectReference.spec S r xml) multiple v l params embed)
    {f : BnodeAssignment i.idom}
    (sat : GraphDen.HoldsAll i f (.ofList (premise doc second))) :
    (reduct S r xml sem voc f).holds (assertion doc second) := by
  obtain ⟨mem,pair⟩ := shape sat
  exact (Tests.paired_extension pair
    (reduct_role S r xml sem voc f (ref doc "p"))
    (reduct_role S r xml sem voc f (ref doc second))
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ eq => eq)
    sem.tables (i.iIri (ref doc "i"))).mpr mem

private theorem transfer (hx : resourceOnly (premise doc second) = true)
    (sat : Rdf2004.Consistent (DirectReference.spec S r xml) multiple
      (· = graph2004 (premise doc second) hx)) :
    ∃ (Obj Data : Type) (I : DS.Interpretation voc Obj Data), I.holds (assertion doc second) := by
  obtain ⟨v,i,l,p,embed,sem,graphs⟩ := sat
  have truth := ((sem.rdf.toRdfs.toRdf.satisfies_project (compatible_resource hx l)).mp
    (graphs _ rfl)).2
  rw [project_resource hx] at truth
  obtain ⟨f,holds⟩ := truth
  exact ⟨i.idom,LiteralDomain i,reduct S r xml sem voc f,paired_assertion S r xml voc sem holds⟩
end

open JointDatatypes (direct source xml)
open Model.Expanded (XmlPair)

/-- Two Direct witnesses.
Says: both class assertions hold in interpretations built from their
RDF-Based models at the same joint datatype map, in either tuple mode.
Does not say: the Direct interpretations coincide or the complete
input documents were mapped and checked for OWL 2 DL conformance. -/
theorem models {o : JointDatatypes.Options} (pair : XmlPair o) (tag : String → Prop)
    (r : Spec2004.Reading) (multiple : Bool) (voc : DS.Vocabulary (direct o)) :
    (∃ (Obj Data : Type) (I : DS.Interpretation voc Obj Data), I.holds (assertion "102" "p")) ∧
    (∃ (Obj Data : Type) (I : DS.Interpretation voc Obj Data), I.holds (assertion "103" "q")) := by
  obtain ⟨first,next⟩ := LinkedListCheck.Tests.models pair tag r multiple
  have lift := @transfer _ _ multiple (source o AliasJoint.admitted tag) r
    (xml o AliasJoint.admitted tag r) voc
  exact ⟨@lift "102" "p" (LinkedListCheck.resource checks.1) first,
    @lift "103" "q" (LinkedListCheck.resource checks.2) next⟩

/-- A vocabulary for one sample. In 102 the two object properties
listed here are the same IRI. -/
def vocabulary {V : Type} (D : DS.DatatypeMap V) (doc second : String) : DS.Vocabulary D :=
  let base := DS.Vocabulary.minimal D
  let x := ref doc
  { base with
    classes c := base.classes c ∨ c = x "a" ∨ c = x "s"
    objects p := base.objects p ∨ p = x "p" ∨ p = x second
    individuals a := a = .named (x "i")
    hasThing := .inl base.hasThing
    hasNothing := .inl base.hasNothing
    hasTopObject := .inl base.hasTopObject
    hasBottomObject := .inl base.hasBottomObject }

/-- Each singleton uses only its own vocabulary. -/
theorem in_scope {V : Type} (D : DS.DatatypeMap V) (doc second : String) :
    ∀ ax, ax = assertion doc second → DS.Scope.axiom (vocabulary D doc second) ax := by
  rintro _ rfl
  simp [assertion,DS.Scope.axiom,DS.Scope.expr,DS.Scope.prop,vocabulary]

private theorem singleton {V : Type} {D : DS.DatatypeMap V} {voc : DS.Vocabulary D}
    {ax : Axiom} (h : ∃ (Obj Data : Type) (I : DS.Interpretation voc Obj Data), I.holds ax) :
    DS.Satisfiable voc (· = ax) := by
  obtain ⟨Obj,Data,I,hit⟩ := h
  refine (DS.satisfiable_iff_satisfied _ _).mpr ⟨Obj,Data,I,?_⟩
  rintro _ rfl
  exact hit

/-- OWL 2 Direct Semantics §2.5.
Says: each scoped singleton is satisfiable over its own vocabulary.
Does not say: this is a Direct Semantics result for all RDF triples
or a test of a normative mapping from RDF graphs to ontologies. -/
theorem satisfiable {o : JointDatatypes.Options} (pair : XmlPair o) (tag : String → Prop)
    (r : Spec2004.Reading) (multiple : Bool) :
    DS.Satisfiable (vocabulary (direct o) "102" "p") (· = assertion "102" "p") ∧
    DS.Satisfiable (vocabulary (direct o) "103" "q") (· = assertion "103" "q") :=
  ⟨singleton (models pair tag r multiple (vocabulary (direct o) "102" "p")).1,
   singleton (models pair tag r multiple (vocabulary (direct o) "103" "q")).2⟩

/-- WebOnt-description-logic-909.
Says: the Direct reading admits a model, but no interpretation
constructed by the reduct above can model those same 38 axioms.
Every such reduct has the entire RDF resource domain as objects.
Does not say: an arbitrary mapping of this RDF/XML document must
yield those axioms, or that all Direct models are reducts. -/
theorem separation909 {V : Type} {D : DS.DatatypeMap V} {multiple : Bool}
    (S : DirectReference.Source D) (r : Spec2004.Reading)
    (xml : DS.XmlLiteral.Laws S.xmlSyntax (S.excluded r) D)
    (voc : DS.Vocabulary D) :
    DS.Satisfiable voc (fun a => a ∈ NominalWitness.Tests.premise) ∧
    ∀ {i : RDF.Interp} {v : Spec2004.Vocabulary} {l : Spec2004.Assignment i}
      {params : Parameters i} {embed : V → i.idom}
      (sem : Rdf2004.Interpretation (DirectReference.spec S r xml) multiple v l params embed)
      (anon : String → i.idom),
      ¬ (reduct S r xml sem voc anon).Model (fun a => a ∈ NominalWitness.Tests.premise) := by
  refine ⟨NominalWitness.Tests.consistent voc,?_⟩
  intro i v l params embed sem anon model
  have one := NominalWitness.Tests.singleton voc _ model
  obtain ⟨n,miss⟩ := missed_number i params.numbers [i.idomWit]
  exact miss (List.mem_singleton.mpr (one.elim _ _))

#print axioms separation909
#print axioms paired_assertion
#print axioms models
#print axioms in_scope
#print axioms satisfiable
end L4Factoidal.OWL.Correspondence.ModelTests
