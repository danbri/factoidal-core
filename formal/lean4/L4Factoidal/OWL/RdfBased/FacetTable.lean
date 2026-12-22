/-
OWL 2 RDF-Based Semantics, second edition, §§4.1, 5.7, Table 5.7.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Semantic_Conditions_for_Datatype_Restrictions

The facet space and facet-to-value mapping come from a datatype
interpretation. Restriction nodes and facet names are interpreted in
the same universe as every other resource.
-/
import L4Factoidal.OWL.RdfBased.VocabularyTables

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF RL

/-- FS and F2V after identifying each datatype with its interpretation.
Different facet IRIs can denote the same resource. IF2V must then be
well defined on all admissible arguments. -/
structure Facets (i : Interp) where
  space : i.idom → WfIri → i.idom → Prop
  values : i.idom → WfIri → i.idom → i.idom → Prop
  subset : ∀ d f v x, space d f v → values d f v x → icext i x d
  coherent : ∀ d f g v, space d f v → space d g v → i.iIri f = i.iIri g →
    ∀ x, values d f v x ↔ values d g v x

namespace Facets
variable {i : Interp} (F : Facets i)

def IFS (d p v : i.idom) : Prop :=
  ∃ f, i.iIri f = p ∧ F.space d f v

def IF2V (d p v x : i.idom) : Prop :=
  ∃ f, i.iIri f = p ∧ F.space d f v ∧ F.values d f v x

theorem denotation {d v : i.idom} {f : WfIri} (ok : F.space d f v) (x : i.idom) :
    F.IF2V d (i.iIri f) v x ↔ F.values d f v x := by
  constructor
  · rintro ⟨g,eq,hg,hx⟩
    exact (F.coherent d g f v hg ok eq x).mp hx
  · exact fun hx => ⟨f,rfl,ok,hx⟩

end Facets

/-- Every sequence and every simultaneous choice of one property and
value per position must satisfy this implication. The guard is IP.
Being a data property and having an admissible value are conclusions. -/
def FacetTable (i : Interp) (F : Facets i) : Prop :=
  ∀ z d s nodes, SeqIs i s nodes →
    i.iext (i.iIri VocabularyTables.owlOnDatatype) z d →
    i.iext (i.iIri VocabularyTables.owlWithRestrictions) z s →
    ∀ f v : Fin nodes.length → i.idom,
    (∀ j, icext i (f j) (i.iIri RDFS.rdfProperty)) →
    (∀ j, i.iext (f j) (nodes.get j) (v j)) →
    (∀ j, icext i (f j) (i.iIri owlDatatypeProperty) ∧
      icext i (v j) (i.iIri RDFS.rdfsLiteral) ∧ F.IFS d (f j) (v j)) ∧
    ∀ x, icext i x z ↔ icext i x d ∧ ∀ j, F.IF2V d (f j) (v j) x

namespace FacetTable
variable {i : Interp} {F : Facets i} {z d s : i.idom}
  (h : FacetTable i F) (base : i.iext (i.iIri VocabularyTables.owlOnDatatype) z d)
  (decl : i.iext (i.iIri VocabularyTables.owlWithRestrictions) z s)

include h base decl

theorem empty (nil : s = i.iIri rdfNil) (x : i.idom) : icext i x z ↔ icext i x d := by
  have eq := (h z d s [] nil base decl Fin.elim0 Fin.elim0
    (fun j => j.elim0) (fun j => j.elim0)).2 x
  exact eq.trans (and_iff_left (fun j => j.elim0))

theorem invalid {u p v : i.idom} (seq : SeqIs i s [u])
    (prop : icext i p (i.iIri RDFS.rdfProperty)) (edge : i.iext p u v)
    (bad : ¬ F.IFS d p v) : False := by
  have ok := (h z d s [u] seq base decl (fun _ => p) (fun _ => v)
    (fun _ => prop) (fun j => by
      have eq : j = 0 := by apply Fin.ext; have := j.isLt; simp at *
      rw [eq]; exact edge)).1 0
  exact bad ok.2.2

#print axioms Facets.denotation
#print axioms empty
#print axioms invalid
end FacetTable
end L4Factoidal.OWL.RdfBased
