/-
OWL 2 Mapping to RDF Graphs, second edition, §§3.1–3.2.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
OWL 2 Structural Specification §3.6, CP 1–5.

Two readings of the variable y of Table 5. All other tables and the
include and import relations are common. In particular the choice is
made only on the residual graph after matching the ontology header.
-/
import L4Factoidal.OWL.MappingListReadings
import L4Factoidal.OWL.MappingFamily

namespace L4Factoidal.OWL.Mapping.FirstReading
open L4Factoidal.RDF Struct Struct.Imports

/-- The graph seen by Tables 7–10. Only Table 5 depends on y. -/
def body (r : FirstReading) (g : GraphDen) : GraphDen := table6 (r.remainder g)

/-- Remaining stages of §3 on a given header and the graph after
Table 6. Preserve the pre-annotation graph for RIND and for assertions.
Axioms are compared using the structural identities in Mapping.ontology. -/
def Completes (h : Header) (b : GraphDen) (imp : Declarations) (o : StructuralOntology) : Prop :=
  Compatible (AllDecl b imp) ∧
  ∃ (s : ANN.State) (a : Assignments) (afterExpr afterAxioms : GraphDen) (ordinary legacy : Axioms.Result),
    ANN.Run (AllDecl b imp .annotationProperty) (ANN.start b) s ∧
    SeparateLists s.graph ∧
    Expressions.Run (initial (AllDecl b imp)) s.graph a afterExpr ∧
    Axioms.Run a s.ann afterExpr ordinary afterAxioms ∧
    Axioms.LegacyRun a afterAxioms legacy ∧
    ontology h s b ordinary legacy = o

def Parses (r : FirstReading) (g : GraphDen) (imp : Declarations) (o : StructuralOntology) : Prop :=
  Input g ∧ ∃ h : Header, Header.Unique g h ∧ Completes h (r.body (h.residual g)) imp o

def Maps (r : FirstReading) (fetch : WfIri → Option GraphDen)
    (g : GraphDen) (imp : Declarations) (o : StructuralOntology) : Prop :=
  Input g ∧ ∃ expanded, Includes fetch g expanded ∧ r.Parses expanded imp o

variable {g : GraphDen} {imp : Declarations} {o : StructuralOntology}
  {fetch : WfIri → Option GraphDen}

theorem parses_iriOrBlank : Parses .iriOrBlank g imp o ↔ Mapping.Parses g imp o := by
  constructor
  · rintro ⟨inp,h,unique,compat,s,a,u,w,ordinary,legacy,ann,lists,expr,axs,last,eq⟩
    exact ⟨⟨h,s,a,u,w,ordinary,legacy,inp,⟨unique,compat,ann⟩,lists,expr,axs,last⟩,eq⟩
  · rintro ⟨d,rfl⟩
    exact ⟨d.input,d.header,d.prepared.unique,d.prepared.compatible,d.collected,d.maps,
      d.afterExpressions,d.afterAxioms,d.ordinary,d.legacy,d.prepared.run,d.lists,
      d.expressions,d.axioms,d.compatibility,rfl⟩

theorem maps_iriOrBlank : Maps .iriOrBlank fetch g imp o ↔ Mapping.Maps fetch g imp o := by
  simp only [Maps,Mapping.Maps,parses_iriOrBlank]

theorem no_imports (r : FirstReading)
    (none : ∀ x i, (⟨x, owlImports, .iri i⟩ : Triple) ∉ g) :
    r.Maps fetch g imp o ↔ r.Parses g imp o := by
  simp only [Maps,Includes.no_imports none,exists_eq_left]
  exact and_iff_right_of_imp And.left

/-- The outcomes can differ only where a list type survives the
narrow reading but is redundant under the literal reading. -/
def Same (g : GraphDen) : Prop :=
  ∀ t ∈ table5 g, ¬ RedundantListTypes.Redundant g t

theorem same_iff (g : GraphDen) :
    Same g ↔ remainder .anyObject g = remainder .iriOrBlank g := by
  constructor
  · intro h
    apply GraphDen.ext
    intro t
    change (t ∈ g ∧ ¬ (Redundant g t ∨ RedundantListTypes.Redundant g t)) ↔
      t ∈ g ∧ ¬ Redundant g t
    exact ⟨fun k => ⟨k.1,fun r => k.2 (.inl r)⟩,
      fun k => ⟨k.1,fun r => r.elim k.2 (h t k)⟩⟩
  · intro eq t ht red
    obtain ⟨yes,no⟩ := extra_removal.mpr ⟨ht,red⟩
    exact no (eq.symm ▸ yes)

theorem parses_same (same : ∀ h : Header, Header.Unique g h → Same (h.residual g)) :
    Parses .anyObject g imp o ↔ Mapping.Parses g imp o := by
  rw [← parses_iriOrBlank]
  apply and_congr_right
  intro _
  apply exists_congr
  intro h
  apply and_congr_right
  intro unique
  rw [body,body,(same_iff _).mp (same h unique)]

/-- A type rdf:List cannot trigger a Table 6 replacement or addition.
All other triples survive or are replaced in exactly the same way. -/
private theorem retained {t : Triple} (r : FirstReading)
    (other : ¬ (t.p = rdfType ∧ t.o = .iri rdfList)) :
    t ∈ body r g ↔ t ∈ declarationResidual g := by
  cases r with
  | iriOrBlank => rfl
  | anyObject =>
    constructor
    · rintro ⟨u,⟨mem,no⟩,rep⟩
      exact ⟨u,⟨mem,fun red => no (.inl red)⟩,rep⟩
    · rintro ⟨u,⟨mem,no⟩,rep⟩
      refine ⟨u,⟨mem,fun h => h.elim no ?_⟩,rep⟩
      intro list
      rcases rep with ⟨_,rfl⟩ | ⟨op,_⟩ | ⟨oc,_⟩
      · exact other ⟨list.1,list.2.1⟩
      · exact (by decide : rdfList ≠ owlOntologyProperty)
          (Term.iri.inj (list.2.1.symm.trans op.2))
      · have m := oc.2
        rw [list.2.1] at m
        exact (by decide : Term.iri rdfList ∉ [.iri owlInverseFunctionalProperty,
          .iri owlTransitiveProperty,.iri owlSymmetricProperty]) m

theorem decl_eq (r : FirstReading) (g : GraphDen) :
    Decl (body r g) = Decl (declarationResidual g) := by
  funext k i
  apply propext
  have kind : rdfList ≠ declarationType k := by cases k <;> decide
  unfold Decl
  apply or_congr
  · exact retained r (fun h => kind (Term.iri.inj h.2.symm))
  · apply exists_congr
    intro b
    rw [reifiedDeclaration_iff,reifiedDeclaration_iff]
    exact and_congr (retained r (fun h =>
      (by decide : owlAxiom ≠ rdfList) (Term.iri.inj h.2)))
      (and_congr (retained r (fun h => (by decide : owlAnnotatedSource ≠ rdfType) h.1))
        (and_congr (retained r (fun h => (by decide : owlAnnotatedProperty ≠ rdfType) h.1))
          (retained r (fun h => (by decide : owlAnnotatedTarget ≠ rdfType) h.1))))

variable {Id : Type} (r : FirstReading) (F : Index Id)

/-- CP 3.1 takes declarations from each imported document's own body. -/
def imported (x : Id) : Declarations := fun k i => ∃ p, F.imports x p ∧
  Decl (r.body ((F.header p).residual (F.expanded p))) k i

theorem imported_eq (x : Id) : r.imported F x = F.imported x := by
  funext k i
  simp only [imported,decl_eq,Index.imported,Index.body]

/-- The same choice applies to every member of the closure. -/
def Populated (fetch : WfIri → Option GraphDen) (start : WfIri) (root : Id)
    (doc : Id → StructuralOntology) : Prop :=
  F.Analyzed fetch start root ∧ ∀ x, Closure F.edge root x →
    r.Parses (F.expanded x) (r.imported F x) (doc x)

theorem populated_iriOrBlank (start : WfIri) (root : Id) (doc : Id → StructuralOntology) :
    Populated .iriOrBlank F fetch start root doc ↔ F.Populated fetch start root doc := by
  simp only [Populated,imported_eq,parses_iriOrBlank]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.toAnalyzed,h.parsed⟩⟩

theorem populated_same {start : WfIri} {root : Id} {doc : Id → StructuralOntology}
    (same : ∀ x, Closure F.edge root x → Same ((F.header x).residual (F.expanded x))) :
    Populated .anyObject F fetch start root doc ↔ F.Populated fetch start root doc := by
  rw [← populated_iriOrBlank]
  unfold Populated
  apply and_congr_right
  intro analyzed
  apply forall_congr'
  intro x
  apply forall_congr'
  intro path
  rw [imported_eq,imported_eq,parses_iriOrBlank]
  apply parses_same
  intro h unique
  rw [(analyzed.document x path).2.2.2.2 h unique.1]
  exact same x path

#print axioms parses_iriOrBlank
#print axioms maps_iriOrBlank
#print axioms no_imports
#print axioms same_iff
#print axioms parses_same
#print axioms decl_eq
#print axioms imported_eq
#print axioms populated_iriOrBlank
#print axioms populated_same
end L4Factoidal.OWL.Mapping.FirstReading
