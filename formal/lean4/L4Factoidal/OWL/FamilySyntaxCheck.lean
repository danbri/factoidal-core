/-
Finite OWL 2 Structural Specification checks for one resolved family.
Keep the written sources separate from their axiom closures. The two
version conventions are recommendations. Neither affects mandatory.
-/
import L4Factoidal.OWL.FamilySyntax
import L4Factoidal.OWL.ArityCheck
import L4Factoidal.OWL.TopDataCheck
import L4Factoidal.OWL.DatatypeDefinitionCheck
import L4Factoidal.OWL.DatatypeOrderCheck
import L4Factoidal.OWL.VocabularyCheck
import L4Factoidal.OWL.VersionCheck
import L4Factoidal.OWL.MappingClosure

namespace L4Factoidal.OWL.FamilySyntaxCheck
open Struct Struct.DL Struct.Imports Struct.Structural L4Factoidal.RDF

structure Report where
  headers : Bool
  annotationNames : Bool
  arity : Bool
  entities : Bool
  topData : Bool
  typing : Bool
  definitions : Bool
  ordering : Bool
  uniqueNames : Bool
  compatibleVersions : Bool
  deriving Repr, BEq, DecidableEq

def Report.mandatory (s : Report) :=
  s.headers && s.annotationNames && s.arity && s.entities && s.topData && s.typing &&
  s.definitions && s.ordering

variable {Id V : Type} {F : Family Id} {root : Id} {s : Report}

structure Report.Spec (s : Report) (F : Family Id) (root : Id) : Prop where
  headers : s.headers = true ↔ ∀ o, Closure F.edge root o → Header (F.doc o)
  annotationNames : s.annotationNames = true ↔ ∀ o, Closure F.edge root o →
    ∀ a, (ontologyId (F.doc o)).annotations a → AnnotationNames a
  arity : s.arity = true ↔ ∀ o, Closure F.edge root o → Arity.ontology (F.doc o)
  entities : s.entities = true ↔ ∀ k i, Occurs (F.identities root) k i → Permitted k i
  topData : s.topData = true ↔ TopData (F.identities root)
  typing : s.typing = true ↔ ∀ o, Closure F.edge root o → Typing (F.identities o)
  definitions : s.definitions = true ↔ ∀ o, Closure F.edge root o →
    ∀ d, Datatype.occurs (F.identities o) d → Datatype.Classified StandardDatatype (F.identities o) d
  ordering : s.ordering = true ↔ Datatype.Ordered (F.identities root)
  uniqueNames : s.uniqueNames = true ↔ F.UniqueNames root
  compatibleVersions : s.compatibleVersions = true ↔ F.Compatible root

theorem Report.Spec.mandatory (ok : s.Spec F root) :
    s.mandatory = true ↔ F.Syntax root := by
  simp only [Report.mandatory,Bool.and_eq_true,ok.headers,ok.annotationNames,
    ok.arity,ok.entities,ok.topData,ok.typing,ok.definitions,ok.ordering]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨h,a⟩,n⟩,e⟩,d⟩,t⟩,f⟩,r⟩ => ⟨h,a,n,e,d,t,f,r⟩,
    fun x => ⟨⟨⟨⟨⟨⟨⟨x.headers,x.annotationNames⟩,x.arity⟩,x.entities⟩,x.topData⟩,
      x.typing⟩,x.definitions⟩,x.ordering⟩⟩

theorem Report.Spec.conditions (ok : s.Spec F root) (standard : DS.DatatypeMap V) :
    F.Conditions standard root ↔ s.mandatory = true ∧ F.FurtherConditions root standard := by
  rw [Family.conditions_split,ok.mandatory]

/-- The diagnostic fields depend on the presented sources and
closures, even if the order and repetition of their enumerations vary. -/
theorem Report.Spec.unique {t : Report} (x : s.Spec F root) (y : t.Spec F root) : s = t := by
  have := Bool.eq_iff_iff.mpr (x.headers.trans y.headers.symm)
  have := Bool.eq_iff_iff.mpr (x.annotationNames.trans y.annotationNames.symm)
  have := Bool.eq_iff_iff.mpr (x.arity.trans y.arity.symm)
  have := Bool.eq_iff_iff.mpr (x.entities.trans y.entities.symm)
  have := Bool.eq_iff_iff.mpr (x.topData.trans y.topData.symm)
  have := Bool.eq_iff_iff.mpr (x.typing.trans y.typing.symm)
  have := Bool.eq_iff_iff.mpr (x.definitions.trans y.definitions.symm)
  have := Bool.eq_iff_iff.mpr (x.ordering.trans y.ordering.symm)
  have := Bool.eq_iff_iff.mpr (x.uniqueNames.trans y.uniqueNames.symm)
  have := Bool.eq_iff_iff.mpr (x.compatibleVersions.trans y.compatibleVersions.symm)
  cases s
  cases t
  congr

/-- The closure presentation for a key contains all its axioms.
A nested closure can be smaller than the root's presentation. -/
def review [DecidableEq Id] (root : Id) (keys : List Id) (mem : root ∈ keys)
    (docs : Id → Ontology) (closures : (i : Id) → i ∈ keys → Ontology) : Report :=
  ⟨keys.all fun i => VocabularyCheck.header (docs i),
   keys.all fun i => VocabularyCheck.annotationProperties (docs i),
   keys.all fun i => ArityCheck.check (docs i),
   VocabularyCheck.check (closures root mem), TopDataCheck.check (closures root mem),
   keys.attach.all fun i => (TypingCheck.check (closures i.val i.property)).typed,
   keys.attach.all fun i => DatatypeDefinitionCheck.check (closures i.val i.property),
   DatatypeOrderCheck.check (closures root mem),
   VersionCheck.unique keys docs, VersionCheck.compatible keys docs⟩

private theorem each {keys : List Id} (reach : ∀ i, i ∈ keys ↔ Closure F.edge root i)
    (p : Id → Bool) (q : Id → Prop) (iff : ∀ i ∈ keys, p i = true ↔ q i) :
    keys.all p = true ↔ ∀ i, Closure F.edge root i → q i := by
  rw [List.all_eq_true]
  exact ⟨fun h i path => (iff i ((reach i).mpr path)).mp (h i ((reach i).mpr path)),
    fun h i mem => (iff i mem).mpr (h i ((reach i).mp mem))⟩

private theorem eachMember {keys : List Id} (reach : ∀ i, i ∈ keys ↔ Closure F.edge root i)
    (p : { i // i ∈ keys } → Bool) (q : Id → Prop)
    (iff : ∀ i h, p ⟨i,h⟩ = true ↔ q i) :
    keys.attach.all p = true ↔ ∀ i, Closure F.edge root i → q i := by
  rw [List.all_eq_true]
  exact ⟨fun h i path => (iff i ((reach i).mpr path)).mp (h _ (List.mem_attach ..)),
    fun h i _ => (iff _ _).mpr (h _ ((reach _).mp i.property))⟩

theorem review_spec [DecidableEq Id] {keys : List Id} {docs : Id → Ontology}
    {closures : (i : Id) → i ∈ keys → Ontology}
    (reach : ∀ i, i ∈ keys ↔ Closure F.edge root i)
    (source : ∀ i ∈ keys, (docs i).written = F.doc i)
    (ids : ∀ i (h : i ∈ keys), (ontologyId (closures i h).written).axioms = F.identities i) :
    (review root keys ((reach root).mpr .self) docs closures).Spec F root := by
  have first := ids root ((reach root).mpr .self)
  refine ⟨each reach _ _ ?_,each reach _ _ ?_,each reach _ _ ?_,?_,?_,
    eachMember reach _ _ ?_,eachMember reach _ _ ?_,?_,
    VersionCheck.unique_iff reach source,VersionCheck.compatible_iff reach source⟩
  · intro i mem
    rw [VocabularyCheck.header_iff,source i mem]
  · intro i mem
    rw [VocabularyCheck.annotationProperties_iff,source i mem]
    rfl
  · intro i mem
    rw [ArityCheck.check_iff,source i mem]
  · rw [review,VocabularyCheck.check_iff,first]
  · exact TopDataCheck.closure first
  · intro i mem
    rw [TypingCheck.check_iff,ids i mem]
  · intro i mem
    rw [DatatypeDefinitionCheck.check_iff,ids i mem]
  · rw [review,DatatypeOrderCheck.check_iff,first]

/-- Standalone clients accept only roots without imports. -/
def standalone (doc : Ontology) : Option Report :=
  if doc.imports.isEmpty then some (review () [()] List.mem_cons_self (fun _ => doc) (fun _ _ => doc)) else none

def single (doc : Ontology) : Family Unit where
  doc _ := doc.written
  resolve _ := none
  apart _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _

theorem standalone_spec {o : Ontology} (hit : standalone o = some s) :
    o.imports = [] ∧ s.Spec (single o) () := by
  simp only [standalone,List.isEmpty_iff] at hit
  split at hit
  · rename_i h
    obtain rfl := Option.some.inj hit
    refine ⟨h,review_spec (fun i => ?_) (fun _ _ => rfl) ?_⟩
    · cases i
      exact ⟨fun _ => .self,fun _ => by simp⟩
    · rintro ⟨⟩ _
      change image axiomId o.written.axioms = image axiomId ((single o).axiomSet ())
      congr 1
      funext a
      exact propext ⟨fun ha => ⟨(),.self,ha⟩,fun ⟨_,_,ha⟩ => ha⟩
  · contradiction

#print axioms Report.Spec.mandatory
#print axioms Report.Spec.conditions
#print axioms Report.Spec.unique
#print axioms review_spec
#print axioms standalone_spec
end L4Factoidal.OWL.FamilySyntaxCheck

namespace L4Factoidal.OWL.Mapping.Resolve.Result
open L4Factoidal.RDF FamilySyntaxCheck

variable {r : Retrieval} {start : WfIri} (out : Result r start)

def syntaxReport := review out.root out.keys out.root_mem out.docs out.closureAt

theorem syntaxReport_spec : out.syntaxReport.Spec out.family out.root :=
  review_spec out.keys_iff (fun _ _ => rfl) (fun _ h => out.closureAt_ids h)

theorem conditions_iff {V : Type} (standard : DS.DatatypeMap V) :
    out.family.Conditions standard out.root ↔ out.syntaxReport.mandatory = true ∧
      out.family.FurtherConditions out.root standard :=
  out.syntaxReport_spec.conditions standard

#print axioms syntaxReport_spec
#print axioms conditions_iff
end L4Factoidal.OWL.Mapping.Resolve.Result
