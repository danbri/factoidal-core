/-
RDF Semantics (2004) §5.1 and OWL 2 RDF-Based Semantics (2012)
Definitions 4.1–4.5 and Table 5.13.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#dtype_interp
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

At each occurrence require coverage of its actual RDF 2004 form.
In particular the published reading can omit a plain literal when
only the typed literal occurs, or vice versa.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.StringIdentity
open L4Factoidal.RDF Spec2004 RL

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
  {i : RDF.Interp} {v : Vocabulary} {l : Assignment i} {p : Parameters i}
  {embed : A → i.idom} {s t : String} {x y : Object}

/-- Either untagged spelling of a string. Only the typed spelling
requires a successful lexical mapping. -/
def Form (D : Rdf2004.Specification A) (x : Object) (s : String) : Prop :=
  x = .plain ⟨s,none⟩ ∨ (x = .typed ⟨s,xsdString⟩ ∧
    ∃ b, (D.ref.meaning xsdString).lexical s = some b)

variable (sem : Rdf2004.Interpretation D multiple v l p embed) (a : BnodeAssignment i.idom)
include sem

theorem value (occurs : v.CoversObject x) (form : Form D x s) :
    l.object a x = embed (D.data.plain ⟨s,none⟩) ∧
    D.data.Active v (D.data.plain ⟨s,none⟩) := by
  rcases form with rfl | ⟨rfl,b,read⟩
  · exact ⟨sem.rdf.plainValue _ occurs,.inl ⟨_,occurs,rfl⟩⟩
  · obtain ⟨k,hk,_,lex⟩ := D.standard_entry xsdString (by decide)
    have hit := (lex s).trans read
    rw [← D.strings _ _ read]
    exact ⟨sem.rdf.valid _ occurs b ⟨k,sem.rdf.denotes hk,hit⟩,
      .inr ⟨_,_,hk,.inr (D.data.inSpace _ _ hk _ _ hit)⟩⟩

/-- Denotation equality is precisely text equality here. The RDF
terms can be different even when the texts are equal. -/
theorem equal_iff (cx : v.CoversObject x) (cy : v.CoversObject y)
    (fx : Form D x s) (fy : Form D y t) : l.object a x = l.object a y ↔ s = t := by
  obtain ⟨ex,ax⟩ := value sem a cx fx
  obtain ⟨ey,ay⟩ := value sem a cy fy
  rw [ex,ey]
  exact ⟨fun eq => congrArg Plain.text
    (D.data.plain_injective _ _ (sem.rdf.faithful _ _ ax ay eq)),by rintro rfl; rfl⟩

/-- Functional properties cannot relate one subject to two such
values with different texts. No assertion of functionality follows
from a key or from inverse functionality. -/
theorem functional {q u : i.idom} (func : icext i q (i.iIri owlFunctionalProperty))
    (cx : v.CoversObject x) (cy : v.CoversObject y) (fx : Form D x s) (fy : Form D y t)
    (left : i.iext q u (l.object a x)) (right : i.iext q u (l.object a y)) : s = t :=
  (equal_iff sem a cx cy fx fy).mp
    (((sem.tables.properties.functional q).mp func).2 _ _ _ left right)

#print axioms value
#print axioms equal_iff
#print axioms functional
end L4Factoidal.OWL.RdfBased.StringIdentity
