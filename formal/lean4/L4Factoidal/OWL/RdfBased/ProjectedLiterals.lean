/-
A sufficient recogniser for the vocabulary of a model of OWL 2
RDF-Based Semantics. An RDF 2004 typed literal can be well-formed
without having a lexical value. Readability is a condition for this
construction only. We check both readings of a shared xsd:string.
-/
import L4Factoidal.OWL.RdfBased.JointReadable
import L4Factoidal.OWL.RdfBased.Model.CarrierGraphs
import L4Factoidal.OWL.RdfBased.Rename

namespace L4Factoidal.OWL.RdfBased.ProjectedLiterals
open L4Factoidal.RDF Spec2004 JointDatatypes

private def accepts : Term → Bool
  | .literal l => l.val.langTag.isSome || JointReadable.check ⟨l.val.lexicalForm,l.val.datatype⟩
  | .iri _ | .bnode _ => true
  | .tripleTerm .. => false

def check (xs : List Triple) := xs.all (fun t => accepts t.o)

theorem check_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,List.all_eq_true,same]

variable {g : Graph2004} {pg : g.Projectable} {xs : List Triple}

theorem readable (o : Options) (iri : WfIri → Prop) (tag : String → Prop) (r : Reading)
    (ok : check xs = true) (eq : g.project pg = .ofList xs) :
    Model.Carrier.Readable (rdf o iri tag r) g := by
  rintro t ⟨⟨s,p,obj⟩,mem,eqo⟩
  change obj = .typed t at eqo
  subst obj
  have hit : (Statement.mk s p (.typed t)).project (pg _ mem) ∈ GraphDen.ofList xs := by
    rw [← eq]
    exact Graph2004.mem_project_iff.mpr ⟨_,mem,rfl⟩
  exact JointReadable.sound o iri tag r (List.all_eq_true.mp ok _ hit)

variable {A : Type} {D : Rdf2004.Specification A}

/-- Renaming keeps the entire vocabulary needed by this graph. -/
theorem covers (valid : g.Valid D.syntaxRules) (read : Model.Carrier.Readable D g) :
    (Rename.vocab D (Model.scope D g.vocabulary.plain)).Covers g := by
  apply Vocabulary.covers_iff.mpr
  refine ⟨valid.1,fun _ h => h,?_⟩
  intro t ht
  obtain ⟨d,x,entry,val⟩ := read t ht
  exact ⟨⟨d,x,entry,val⟩,d,entry⟩

/-- An actual literal of the graph denotes a member of LV.
Use the interpretation's own literal assignment. -/
theorem literal {v : Vocabulary} {i : RDF.Interp} {l : Assignment i}
    {p : Parameters i} {embed : A → i.idom} {multiple : Bool}
    (model : Rdf2004.Interpretation D multiple v l p embed)
    (read : Model.Carrier.Readable D g) (cover : v.Covers g)
    (a : BnodeAssignment i.idom) {s : Statement} (mem : g s)
    {w : WfLiteral} (obj : s.o.project (pg _ mem) = .literal w) :
    TypeOf i (l.object a s.o) RDFS.rdfsLiteral := by
  have covered := (cover _ mem).2.2
  cases ho : s.o with
  | iri | bnode =>
    generalize pg _ mem = ok at obj
    revert obj ok
    rw [ho]
    intro _ eq
    contradiction
  | plain x =>
    rw [ho] at covered
    exact model.rdf.plain _ covered
  | typed y =>
    rw [ho] at covered
    obtain ⟨d,x,entry,val⟩ := read y ⟨_,mem,ho⟩
    exact model.rdf.reads_literal covered ⟨d,model.rdf.denotes entry,val⟩

#print axioms check_congr
#print axioms readable
#print axioms covers
#print axioms literal
end L4Factoidal.OWL.RdfBased.ProjectedLiterals
