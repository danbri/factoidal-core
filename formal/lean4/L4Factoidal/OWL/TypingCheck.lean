/-
OWL 2 Structural Specification (2012), §§5.8.1 and 5.8.2.
The caller supplies the axioms of one complete closure. An ontology
with unresolved imports does not in general provide that closure.
For an individual member, incompatible uses still refute typing
in every extension. The input language and §11 remain separate.
-/
import L4Factoidal.OWL.BodyOccurrences
import L4Factoidal.OWL.PropertyOccurrences
import L4Factoidal.OWL.DatatypeOccurrences
import L4Factoidal.OWL.TypingDecision
import L4Factoidal.OWL.DLImports

namespace L4Factoidal.OWL.TypingCheck
open Struct Struct.Structural Struct.DL L4Factoidal.RDF

private def fromBody : EntityKind → Bool
  | .cls | .dataProperty | .namedIndividual => true
  | .objectProperty | .annotationProperty | .datatype => false

def entities (a : Axiom) : List Entry :=
  (body a).filter (fun x => fromBody x.1) ++
  (objects a).map (Prod.mk .objectProperty) ++
  (annotations a).map (Prod.mk .annotationProperty) ++
  (datatypes a).map (Prod.mk .datatype)

theorem entities_iff (a : Axiom) (k : EntityKind) (i : WfIri) :
    (k,i) ∈ entities a ↔ Entity.inAxiom (axiomId a) k i := by
  simp only [entities,List.mem_append,List.mem_filter,body_iff,List.mem_map,Prod.mk.injEq]
  cases k <;> simp [fromBody,objects_iff,annotations_iff,datatypes_iff] <;> rfl

def signature (o : Ontology) : List Entry := (o.axioms.flatMap entities).eraseDups

theorem signature_spec (o : Ontology) :
    Enumerates (signature o) (ontologyId o.written).axioms := by
  intro k i
  rw [signature,List.mem_eraseDups,List.mem_flatMap]
  constructor
  · rintro ⟨a,h,use⟩
    exact ⟨_,⟨a,h,rfl⟩,(entities_iff a k i).mp use⟩
  · rintro ⟨_,⟨a,h,rfl⟩,use⟩
    exact ⟨a,h,(entities_iff a k i).mpr use⟩

def check (o : Ontology) : Result := review o (signature o)

theorem check_spec (o : Ontology) :
    (check o).Spec (ontologyId o.written).axioms := review_spec o (signature_spec o)

theorem check_congr {p q : Ontology}
    (same : (ontologyId p.written).axioms = (ontologyId q.written).axioms) :
    check p = check q := (check_spec p).unique (same.symm ▸ check_spec q)

theorem check_iff (o : Ontology) :
    (check o).typed = true ↔ Typing (ontologyId o.written).axioms := (check_spec o).typed

variable {Id V : Type} {F : Family Id} {root doc : Id} {standard : DS.DatatypeMap V}
    {o : Ontology}

/-- A presentation of exactly the identities in a given axiom closure
supplies both the mandatory and optional decisions for that closure. -/
theorem closure (same : (ontologyId o.written).axioms = F.identities root) :
    (check o).Spec (F.identities root) := same ▸ check_spec o

theorem extension_failure (hit : (check o).compatible = false)
    {ax : AxiomId → Prop} (sub : ∀ a, (ontologyId o.written).axioms a → ax a) :
    ¬ Typing ax := by
  intro typed
  have ok := (check_spec o).extension.mpr ⟨ax,sub,typed⟩
  rw [hit] at ok
  contradiction

theorem imports_failure (hit : (check o).compatible = false) (source : F.doc doc = o.written)
    (reach : Imports.Closure F.edge root doc) : ¬ F.Conditions standard root := by
  intro valid
  refine extension_failure hit ?_ valid.atRoot.closure.typing
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,⟨doc,reach,by simpa only [source] using ha⟩,rfl⟩

#print axioms entities_iff
#print axioms signature_spec
#print axioms check_spec
#print axioms check_congr
#print axioms check_iff
#print axioms closure
#print axioms extension_failure
#print axioms imports_failure
end L4Factoidal.OWL.TypingCheck
