/-
OWL 2 Structural Specification (2012), §§2.4, 3.1, 5.1–5.8 and 10.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

The entity check concerns exactly the supplied axioms. Header IRIs and
ontology annotations belong to the individual document. All checks
assume expanded IRIs and leave literal validity to the datatype map.
-/
import L4Factoidal.OWL.TypingCheck

namespace L4Factoidal.OWL.VocabularyCheck
open Struct Struct.Structural Struct.DL L4Factoidal.RDF Profiles

def reserved (i : WfIri) : Bool :=
  [nsRdf,nsRdfs,nsXsd,nsOwl].any fun ns => i.val.startsWith ns

theorem reserved_iff (i : WfIri) : reserved i = true ↔ Reserved i := by
  rw [reserved,List.any_eq_true,Reserved]
  refine exists_congr fun ns => and_congr_right fun _ => ?_
  rw [String.startsWith_string_iff]
  constructor
  · rintro ⟨suffix,eq⟩
    exact ⟨String.ofList suffix, String.toList_injective (by simpa using eq.symm)⟩
  · rintro ⟨suffix,eq⟩
    exact ⟨suffix.toList,by rw [eq,String.toList_append]⟩

def permitted (k : EntityKind) (i : WfIri) : Bool :=
  if reserved i then decide (Builtin k i) else true

theorem permitted_iff (k : EntityKind) (i : WfIri) :
    permitted k i = true ↔ Permitted k i := by
  unfold permitted
  split
  · rename_i hit
    rw [decide_eq_true_eq,reserved_iff_builtin ((reserved_iff i).mp hit)]
  · rename_i miss
    exact iff_of_true rfl (fun h => (miss ((reserved_iff i).mpr h)).elim)

def check (o : Ontology) : Bool :=
  (TypingCheck.signature o).all fun entry => permitted entry.1 entry.2

theorem check_iff (o : Ontology) :
    check o = true ↔ ∀ k i, Occurs (ontologyId o.written).axioms k i → Permitted k i := by
  rw [check,List.all_eq_true]
  constructor
  · exact fun h k i use => (permitted_iff k i).mp
      (h (k,i) ((TypingCheck.signature_spec o k i).mpr use))
  · rintro h ⟨k,i⟩ mem
    exact (permitted_iff k i).mpr (h k i ((TypingCheck.signature_spec o k i).mp mem))

theorem check_congr {p q : Ontology}
    (same : (ontologyId p.written).axioms = (ontologyId q.written).axioms) :
    check p = check q := by
  rw [Bool.eq_iff_iff,check_iff,check_iff,same]

def header (o : Ontology) : Bool :=
  (o.versionIri.isNone || o.iri.isSome) &&
    (o.iri.all (fun i => !reserved i) && o.versionIri.all (fun i => !reserved i))

theorem header_iff (o : Ontology) : header o = true ↔ Header o.written := by
  simp only [header,Header,OntologyDen.validHeader,Ontology.written]
  cases o.iri <;> cases o.versionIri <;> simp [← Bool.not_eq_true,reserved_iff]

private def propertyTree : Annotation → Bool
  | .mk nested p _ => permitted .annotationProperty p && (nested.map fun a => propertyTree a).all id

private theorem propertyTree_iff (a : Annotation) :
    propertyTree a = true ↔ Arity.AllNodes (Arity.node annotationView)
      (fun h _ => Permitted .annotationProperty h.1) (annotationId a) := by
  induction a using propertyTree.induct with
  | case1 nested p v ih =>
    rw [propertyTree,Bool.and_eq_true,permitted_iff,List.all_map,List.all_eq_true,Arity.allNodes_iff]
    apply and_congr Iff.rfl
    constructor
    · rintro ok _ ⟨x,hx,rfl⟩
      exact (ih x hx).mp (ok x hx)
    · exact fun ok x hx => (ih x hx).mpr (ok _ ⟨x,hx,rfl⟩)

/-- Only the properties in ontology annotations. Axiom annotations
are already included in the entity signature. -/
def annotationProperties (o : Ontology) : Bool := o.annotations.all propertyTree

theorem annotationProperties_iff (o : Ontology) :
    annotationProperties o = true ↔ ∀ a, (ontologyId o.written).annotations a →
      Arity.AllNodes (Arity.node annotationView) (fun h _ => Permitted .annotationProperty h.1) a := by
  rw [annotationProperties,List.all_eq_true]
  constructor
  · rintro ok _ ⟨a,ha,rfl⟩
    exact (propertyTree_iff a).mp (ok a ha)
  · exact fun ok a ha => (propertyTree_iff a).mpr (ok _ ⟨a,ha,rfl⟩)

/-- A failure of any of these checks in a reachable member precludes
the family's DL conditions, even when another member adds declarations. -/
theorem required {Id V : Type} {F : Family Id} {root doc : Id} {standard : DS.DatatypeMap V}
    {o : Ontology} (valid : F.Conditions standard root) (reach : Imports.Closure F.edge root doc)
    (source : F.doc doc = o.written) :
    check o = true ∧ header o = true ∧ annotationProperties o = true := by
  have localOk : SourceConditions standard o.written := source ▸ (valid.sources doc reach).source
  refine ⟨(check_iff o).mpr ?_,(header_iff o).mpr localOk.header,
    (annotationProperties_iff o).mpr ?_⟩
  · rintro k i ⟨_,⟨a,mem,rfl⟩,use⟩
    exact valid.atRoot.closure.entities k i
      ⟨_,⟨a,⟨doc,reach,by simpa only [source] using mem⟩,rfl⟩,use⟩
  · rintro _ ⟨a,mem,rfl⟩
    obtain ⟨S,rootOk,closed⟩ := localOk.annotations a mem
    exact ⟨S,rootOk,fun x hx => ⟨(closed x hx).1.1,(closed x hx).2⟩⟩

#print axioms reserved_iff
#print axioms permitted_iff
#print axioms check_iff
#print axioms check_congr
#print axioms header_iff
#print axioms annotationProperties_iff
#print axioms required
end L4Factoidal.OWL.VocabularyCheck
