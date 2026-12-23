/-
A finite search for conflicting structural premises under the OWL 2
forward mapping. One test per sufficient condition. The absence of a
certificate has no semantic meaning. A reader that accepts a document
still has its own obligations concerning syntax, imports and profiles.
-/
import L4Factoidal.OWL.MappingForwardCheck
import L4Factoidal.OWL.RdfBased.ForwardConflict
import L4Factoidal.OWL.RdfBased.JointValueClashCheck

namespace L4Factoidal.OWL.RdfBased.ForwardCheck
open L4Factoidal.RDF Spec2004 Struct Mapping.ForwardData Mapping.ForwardData.Check
open Struct.DL.DatatypeVocabulary (RealFamily)
open JointValueClash (Different Outside)
open JointDatatypes

inductive Reason where
  | functional | range | excluded | fillers
  deriving DecidableEq

private def fact : Row → Option (WfIri × WfIri × Typed)
  | .assertion q x t | .value q x t => some (q,x,t)
  | _ => none

private def links (o : Ontology) := (rows o).filterMap fact

/-- Representation.
Says: All and only the two supported edge forms appear in the enumeration.
Does not say: It includes inferred edges. -/
private theorem link_iff {o : Ontology} {q x : WfIri} {t : Typed} :
    (q,x,t) ∈ links o ↔ Link o.written q x t := by
  rw [links,List.mem_filterMap]
  constructor
  · rintro ⟨k,h,eq⟩
    cases k <;> simp only [fact,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at eq
    · obtain ⟨rfl,rfl,rfl⟩ := eq
      exact .inl (mem.mp h)
    · obtain ⟨rfl,rfl,rfl⟩ := eq
      exact .inr (mem.mp h)
  · rintro (h | h)
    · exact ⟨_,mem.mpr h,rfl⟩
    · exact ⟨_,mem.mpr h,rfl⟩

/-- Each row is examined by membership in a finite enumeration. -/
private def hit (o : Ontology) : Reason → Row → Bool
  | .functional,.functional q => (links o).any fun (p,x,s) =>
      (links o).any fun (r,y,t) => decide (p = q ∧ r = q ∧ x = y ∧ Different s t)
  | .range,.range q a => (links o).any fun (p,_,t) => decide (p = q ∧ Outside t a)
  | .excluded,.valueSub q c t => (links o).any fun (p,x,s) =>
      decide (p = q ∧ s = t ∧ Row.outside x c ∈ rows o)
  | .fillers,.someData c q a => decide (RealFamily a.val ∧ Row.allData c q xsdString ∈ rows o) &&
      (rows o).any fun k => match k with
        | .member _ b => decide (b = c)
        | _ => false
  | _,_ => false

def check (o : Ontology) (reason : Reason) : Bool :=
  supported o && (rows o).any (hit o reason)

/-- Extensionality.
Says: Reordering and repetition of axioms preserve every conflict check.
Does not say: Arbitrary reformulation preserves search results. -/
theorem check_congr {o u : Ontology} (same : o.written = u.written) (reason : Reason) :
    check o reason = check u reason := by
  have rs (k : Row) : k ∈ rows o ↔ k ∈ rows u := by rw [mem,mem,same]
  have ls (k) : k ∈ links o ↔ k ∈ links u := by
    obtain ⟨q,x,t⟩ := k
    rw [link_iff,link_iff,same]
  have hs (k : Row) : hit o reason k = true ↔ hit u reason k = true := by
    cases reason <;> cases k <;>
      simp only [hit,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,ls,rs]
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,scope,same,List.any_eq_true,rs,hs]

/-- Certificate.
Says: An accepted reason supplies a semantic conflict for any choice of joint
options.
Does not say: Failure supplies a model. -/
theorem conflict (o : Options) {u : Ontology} {reason : Reason}
    (ok : check u reason = true) : Forward.Conflict o u.written := by
  obtain ⟨k,hk,matchK⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  have item := mem.mp hk
  cases reason <;> cases k <;> simp only [hit,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq,Bool.false_eq_true] at matchK
  · obtain ⟨⟨p,x,s⟩,ls,⟨r,y,t⟩,lt,ep,er,ex,ne⟩ := matchK
    dsimp only at ep er ex ne
    subst p r y
    obtain ⟨_,_,_,_,lx,ly,sep⟩ := JointValueClash.different o ne
    exact .functional item (link_iff.mp ls) (link_iff.mp lt) lx ly sep
  · obtain ⟨⟨_,_,t⟩,h,rfl,out⟩ := matchK
    obtain ⟨_,name,_,lex,no⟩ := JointValueClash.outside o out
    exact .range item (link_iff.mp h) name lex no
  · obtain ⟨⟨_,_,_⟩,h,rfl,rfl,neg⟩ := matchK
    exact .excluded (link_iff.mp h) item (mem.mp neg)
  · obtain ⟨⟨ha,all⟩,j,hj,member⟩ := matchK
    cases j <;> simp only [decide_eq_true_eq,Bool.false_eq_true] at member
    cases member
    exact .fillers (mem.mp hj) item (mem.mp all) (JointRange.real_named o ha)
      (by decide) (JointRange.real_string o ha (.inl rfl))

/-- Existence and universal refutation.
Says: at least one Table 1 translation exists, and every translation
is inconsistent under the joint datatype assumptions.
Does not say: the parsed trees are a correct reading of an input file. -/
theorem sound (o : Options) (iri : WfIri → Prop) (tag : String → Prop) (r : Reading)
    (multiple : Bool) {u : Ontology} {reason : Reason} (ok : check u reason = true) :
    (∃ g, Maps u.written g) ∧ ∀ g, Maps u.written g →
      ¬ Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) :=
  ⟨exists_map (Bool.and_eq_true_iff.mp ok).1,fun _ m => (conflict o ok).inconsistent m⟩

#print axioms check_congr
#print axioms conflict
#print axioms sound
end L4Factoidal.OWL.RdfBased.ForwardCheck
