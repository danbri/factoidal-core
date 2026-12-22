/-
The proposed Inconsistent String Pattern with Disjoint Dataproperties
case in third_party/testing/owl/all.rdf has a Functional-Style premise.
Reuse the nine written axioms from PatternScopeTests. The derivation
below uses the semantics directly, independently of PatternCheck.
-/
import L4Factoidal.OWL.DirectPatternClash
import L4Factoidal.OWL.PatternScopeTests
import L4Factoidal.OWL.AxiomAlignment
import L4Factoidal.OWL.RdfBased.JointPatterns
import L4Factoidal.OWL.JointScope
import L4Factoidal.OWL.FunctionalSyntax

namespace L4Factoidal.OWL.DirectPatternClashTests
open L4Factoidal.RDF Struct DS.Pattern RdfBased.JointDatatypes

def fixture : Struct.Ontology := { axioms := PatternScopeTests.premise }

private def a : Individual := .named ⟨"http://example.org/a", rfl⟩
private def p : WfIri := ⟨"http://example.org/dp1", rfl⟩
private def q : WfIri := ⟨"http://example.org/dp2", rfl⟩
private def c : ClassExpr := .cls ⟨"http://example.org/A", rfl⟩
private def form : Form := .group ['a'] ['b','|','c'] []
private def facets := [(iri, Literal.string "a(b|c)")]

theorem language (s : String) : form.language s.toList ↔ s = "ab" ∨ s = "ac" := by
  rw [form,Form.group_iff,show ['b','|','c'].splitOn '|' = [['b'],['c']] by decide +kernel]
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
  rw [← String.toList_inj (s₂ := "ab"),← String.toList_inj (s₂ := "ac")]
  rfl

theorem clash {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    (laws : Laws D) : ¬ DS.Satisfiable v fixture.written.axioms := by
  apply inconsistent v laws (a := a) (c := c) (p := p) (q := q) (ps := [p,q])
    (as₁ := []) (as₂ := []) (as₃ := []) (fs := facets) (d := form)
  · exact List.mem_of_getElem (l := PatternScopeTests.premise) (i := 4) (h := by decide) rfl
  · simp
  · simp
  · decide +kernel
  · exact List.mem_of_getElem (l := PatternScopeTests.premise) (i := 8) (h := by decide) rfl
  · exact List.mem_of_getElem (l := PatternScopeTests.premise) (i := 7) (h := by decide) rfl
  · exact .head _
  · decide +kernel
  · intro s _ hs
    rcases (language s).mp hs with rfl | rfl
    · exact ⟨[],List.mem_of_getElem (l := PatternScopeTests.premise) (i := 5) (h := by decide) rfl⟩
    · exact ⟨[],List.mem_of_getElem (l := PatternScopeTests.premise) (i := 6) (h := by decide) rfl⟩

variable (o : Options)

/-- Scope and the contradiction use the same map and vocabulary. -/
theorem inconsistent_scoped (support : Supports o.patterns) :
    (∀ f, fixture.written.axioms f → DS.Scope.axiom (PatternScopeTests.vocabulary (direct o)) f) ∧
    ¬ DS.Satisfiable (PatternScopeTests.vocabulary (direct o)) fixture.written.axioms :=
  ⟨PatternScopeTests.scope (patterns o support),clash _ (patterns o support)⟩

/-- Require the complete structural axiom set including declarations.
On the observed syntax also verify that agreement on the pattern
fragment suffices for scope. No other lexical assumptions are made. -/
def check (doc : Struct.Ontology) : Bool :=
  decide (AxiomAlignment.check doc fixture = .sameAxioms) &&
    (JointScope.requirements doc).all fun r => decide (r = .patterns)

variable {doc doc' : Struct.Ontology}

theorem check_iff : check doc = true ↔ doc.imports = [] ∧
    doc.structural.axioms = fixture.structural.axioms ∧
    ∀ r ∈ JointScope.requirements doc, r = .patterns := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,AxiomAlignment.sameAxioms_iff,
    show fixture.imports = [] from rfl,true_and,List.all_eq_true,and_assoc]

theorem check_congr (imps : doc.imports.isEmpty = doc'.imports.isEmpty)
    (same : ∀ a, a ∈ doc.axioms ↔ a ∈ doc'.axioms) : check doc = check doc' := by
  have eq : doc.structural.axioms = doc'.structural.axioms := by
    funext x
    simp only [Ontology.structural,Ontology.denote,same]
  apply Bool.eq_iff_iff.mpr
  simp only [check_iff,← List.isEmpty_iff,imps,eq,JointScope.requirements_congr same]

theorem sound (support : Supports o.patterns) (ok : check doc = true) :
    (∀ a ∈ doc.axioms, DS.Scope.axiom (DL.allNames (direct o)) a) ∧
    ¬ DS.Satisfiable (DL.allNames (direct o)) doc.written.axioms := by
  refine ⟨JointScope.scope o (p := doc) ?_,?_⟩
  · intro r hr
    rw [(check_iff.mp ok).2.2 r hr]
    exact support
  have same : (AxiomAlignment.check doc fixture).accepts = true := by
    rw [of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1]
    rfl
  exact fun sat => clash _ (patterns o support) ((AxiomAlignment.consistency _ same).mp sat)

theorem check_fixture : check fixture = true := by
  refine check_iff.mpr ⟨rfl,rfl,?_⟩
  have exactNeeds : JointScope.requirements fixture = [.patterns] := by decide +kernel
  simp [exactNeeds]

-- The catalogue text after XML character reference expansion. This
-- exercises the reader separately from the structural derivation.
private def source : String :=
  "Prefix(:=<http://example.org/>)\n" ++
  "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n" ++
  "Ontology(\n" ++
  "  Declaration(NamedIndividual(:a))\n" ++
  "  Declaration(DataProperty(:dp1))\n" ++
  "  Declaration(DataProperty(:dp2))\n" ++
  "  Declaration(Class(:A))\n" ++
  "  DisjointDataProperties(:dp1 :dp2) \n" ++
  "  DataPropertyAssertion(:dp1 :a \"ab\"^^xsd:string)\n" ++
  "  DataPropertyAssertion(:dp1 :a \"ac\"^^xsd:string)\n" ++
  "  SubClassOf(:A \n" ++
  "    DataSomeValuesFrom(:dp2 DatatypeRestriction(\n" ++
  "      xsd:string \n" ++
  "      xsd:pattern \"a(b|c)\"^^xsd:string)\n" ++
  "    )\n" ++
  "  )\n" ++
  "  ClassAssertion(:A :a)\n" ++
  ")"

#guard (FS.parseOntology source).any check
#guard check {fixture with axioms := fixture.axioms.reverse ++ fixture.axioms}
#guard !check {fixture with axioms := fixture.axioms.drop 1}
#guard !check {fixture with axioms := fixture.axioms.eraseIdx 5}
#guard !check {fixture with axioms := fixture.axioms.eraseIdx 6}
#guard !check {fixture with imports := [p]}
#guard check {fixture with axioms := fixture.axioms.set 4 (.disjointDataProperties [] [q,p])}
#guard !check {fixture with axioms := fixture.axioms.set 4 (.disjointDataProperties [] [q,q])}
#guard !check {fixture with axioms := .functionalDataProperty [] p :: fixture.axioms}

#print axioms language
#print axioms clash
#print axioms inconsistent_scoped
#print axioms check_iff
#print axioms check_congr
#print axioms sound
#print axioms check_fixture
end L4Factoidal.OWL.DirectPatternClashTests
