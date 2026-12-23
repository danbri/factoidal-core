/-
OWL 2 Conformance §§2.1.1, 3.1.2 and 3.2.3 (2012).
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/
Mapping to RDF Graphs §3 and Structural Specification §3.6.

Instantiate the common document relation for RDF/XML. Each possible
root must be considered. The RDF syntax judgement, the existence of
a mapping and the DL conditions on the selected closure are distinct.
-/
import L4Factoidal.OWL.DirectDocument
import L4Factoidal.OWL.ProfileInputFailure

namespace L4Factoidal.OWL.Mapping.FirstReading
open Struct Profiles.Identification Conformance Conformance.DLDocument

variable {Id V : Type} {D : DS.DatatypeMap V}
    (r : FirstReading) (d : RdfInput Id) (role : Purpose)

/-- The candidate at the chosen root will witness both the reverse
mapping and the population through CP 5. -/
def rdfDocument (root : Id) : Profiles.Identification.Input Id where
  purpose := role
  form := .rdfXml d.xml (∃ o, r.Reads d o)
  root := root
  canonical := ∃ S, r.Candidate d root S

def populations (doc : Profiles.Identification.Input Id) (S : DL.Family Id) : Prop :=
  r.Candidate d doc.root S

variable (iri : String → Prop) {S : DL.Family Id} {root : Id}

/-- Syntax in the presence of a witness.
Says: an actual candidate discharges the population and mapping
requirements, leaving the syntax of the retrieved document.
Does not say: a successful mapping establishes RDF/XML validity. -/
theorem readable_iff_xml (cand : r.Candidate d root S) :
    (r.rdfDocument d role root).Readable iri ↔ d.xml := by
  refine ⟨fun ok => ok.1.1,fun xml => ⟨⟨xml,?_⟩,S,cand⟩⟩
  obtain ⟨F,res,pop,_⟩ := cand
  exact ⟨_,F,root,Index.project ∘ S.doc,res,pop,rfl⟩

/-- Equivalence of the input relations.
Says: the same scoped theory and family witness both the RDF/XML
Direct input and the common document relation at some root.
Does not say: the document has a unique reading. -/
theorem dlInput_iff_denotes (v : DS.Vocabulary D) (O : DS.Ontology) :
    r.DLInput d v O ↔
      ∃ k, Denotes iri (r.populations d) v (r.rdfDocument d role k) O := by
  rw [DLInput,admits_candidate]
  constructor
  · rintro ⟨xml,scope,k,F,cand,conditions,same⟩
    exact ⟨k,F,cand,⟨(readable_iff_xml r d role iri cand).mpr xml,conditions⟩,same,scope⟩
  · rintro ⟨k,F,cand,⟨ok,conditions⟩,same,scope⟩
    exact ⟨ok.1.1,scope,k,F,cand,conditions,same⟩

/-- Exclusion.
Says: ruling out every root in the common document relation is
equivalent to absence of DL membership on this Table 5 reading.
Does not say: excluding one root or one family suffices. -/
theorem excluded_iff_no_dl (standard : DS.DatatypeMap V) :
    (∀ k, Excluded iri (r.populations d) standard (r.rdfDocument d role k)) ↔
      ¬ (r.document d standard).inLanguage .dl := by
  constructor
  · rintro all ⟨xml,F,k,S,res,pop,link,valid⟩
    have cand : r.Candidate d k S := ⟨F,res,pop,link⟩
    exact all k S cand ⟨(readable_iff_xml r d role iri cand).mpr xml,valid⟩
  · intro no k S cand ok
    exact no ⟨ok.1.1.1,(admits_candidate r d (fun F k => F.Conditions standard k)).mpr ⟨k,S,cand,ok.2⟩⟩

/-- Task agreement.
Says: independent root choices suffice in exactly the required roles.
Does not say: a missing goal in one format can use another format. -/
theorem question_iff_denotes {I : Purpose → Type} (docs : ∀ x, RdfInput (I x))
    (v : DS.Vocabulary D) (t : Conformance.Task) (O : Purpose → DS.Ontology) :
    r.Question v t docs O ↔ ∀ x, t.uses x →
      ∃ k, Denotes iri (r.populations (docs x)) v (r.rdfDocument (docs x) x k) (O x) :=
  forall_congr' fun x => forall_congr' fun _ => dlInput_iff_denotes r _ x iri v _

#print axioms readable_iff_xml
#print axioms dlInput_iff_denotes
#print axioms excluded_iff_no_dl
#print axioms question_iff_denotes
end L4Factoidal.OWL.Mapping.FirstReading
