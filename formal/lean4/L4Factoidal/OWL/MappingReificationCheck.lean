/-
Finite matching for OWL 2 Mapping to RDF Graphs (second edition),
Tables 8, 10 and 17. The set version is in MappingReification.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
-/
import L4Factoidal.OWL.MappingReification

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF

private def kinds : List WfIri :=
  [owlAxiom, owlAnnotation, owlAllDisjointClasses, owlAllDisjointProperties,
   owlAllDifferent, owlNegativePropertyAssertion]

private theorem mem_kinds (k : WfIri) : k ∈ kinds ↔ ReificationKind k := by
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false, ReificationKind]

def isRIND (xs : List Triple) (x : Subject) : Bool :=
  match x with
  | .iri _ => false
  | .bnode b => kinds.any fun k => xs.contains ⟨.bnode b, rdfType, .iri k⟩

theorem isRIND_iff (xs : List Triple) (x : Subject) :
    isRIND xs x = true ↔ RIND (GraphDen.ofList xs) x := by
  cases x with
  | iri i => simp [isRIND, RIND.not_iri]
  | bnode b =>
    simp only [isRIND, List.any_eq_true, mem_kinds, List.contains_iff_mem, RIND,
      GraphDen.mem_ofList, Subject.bnode.injEq]
    exact (and_iff_right (⟨b, rfl⟩ : ∃ b', b = b')).symm

def frameList (kind : WfIri) (b : BNodeId) (t : Triple) : List Triple :=
  [⟨.bnode b, rdfType, .iri kind⟩,
   ⟨.bnode b, owlAnnotatedSource, t.s.toTerm⟩,
   ⟨.bnode b, owlAnnotatedProperty, .iri t.p⟩,
   ⟨.bnode b, owlAnnotatedTarget, t.o⟩]

theorem ofList_frameList (kind : WfIri) (b : BNodeId) (t : Triple) :
    GraphDen.ofList (frameList kind b t) = frame kind b t := by
  apply GraphDen.ext
  intro u
  simp only [GraphDen.mem_ofList, frameList, List.mem_cons, List.not_mem_nil, or_false]
  rfl

private def candidate (kind : WfIri) : Triple → Option BNodeId
  | ⟨.bnode b, p, .iri k⟩ => if p = rdfType ∧ k = kind then some b else none
  | _ => none

private theorem candidate_iff (kind : WfIri) (u : Triple) (b : BNodeId) :
    candidate kind u = some b ↔ u = ⟨.bnode b, rdfType, .iri kind⟩ := by
  obtain ⟨s,p,o⟩ := u
  cases s <;> cases o <;> simp [candidate]
  exact and_comm

/-- Enumerate every matching blank node. A second complete matching
node must remain visible. Repeated triples do not add another node. -/
def reifiers (xs : List Triple) (kind : WfIri) (t : Triple) : List BNodeId :=
  (xs.filterMap (candidate kind)).eraseDups.filter fun b =>
    (frameList kind b t).all xs.contains

theorem mem_reifiers_iff (xs : List Triple) (kind : WfIri) (t : Triple) (b : BNodeId) :
    b ∈ reifiers xs kind t ↔ Reifies (GraphDen.ofList xs) kind b t := by
  rw [reifiers, List.mem_filter, List.mem_eraseDups, List.mem_filterMap,
    List.all_eq_true, Reifies, ← ofList_frameList]
  simp only [List.contains_iff_mem, candidate_iff]
  constructor
  · exact fun h u hu => h.2 u hu
  · intro h
    refine ⟨⟨_, h (List.mem_cons_self), rfl⟩, fun _ mem => h mem⟩

theorem isRIND_congr {xs ys : List Triple} (h : GraphDen.ofList xs = GraphDen.ofList ys)
    (x : Subject) : isRIND xs x = isRIND ys x := by
  apply Bool.eq_iff_iff.mpr
  rw [isRIND_iff, isRIND_iff, h]

theorem mem_reifiers_congr {xs ys : List Triple} (h : GraphDen.ofList xs = GraphDen.ofList ys)
    (kind : WfIri) (t : Triple) (b : BNodeId) :
    b ∈ reifiers xs kind t ↔ b ∈ reifiers ys kind t := by
  rw [mem_reifiers_iff, mem_reifiers_iff, h]

theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (bs : List α) : bs.eraseDups.Nodup := by
  match bs with
  | [] => simp
  | b :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, eraseDups_nodup (rest.filter fun z => !z == b)⟩
termination_by bs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem reifiers_nodup (xs : List Triple) (kind : WfIri) (t : Triple) :
    (reifiers xs kind t).Nodup :=
  (eraseDups_nodup (xs.filterMap (candidate kind))).sublist (List.filter_sublist)

theorem reifiers_perm {xs ys : List Triple} (h : GraphDen.ofList xs = GraphDen.ofList ys)
    (kind : WfIri) (t : Triple) : (reifiers xs kind t).Perm (reifiers ys kind t) :=
  (List.perm_ext_iff_of_nodup (reifiers_nodup ..) (reifiers_nodup ..)).mpr
    (mem_reifiers_congr h kind t)

#print axioms isRIND_iff
#print axioms ofList_frameList
#print axioms mem_reifiers_iff
#print axioms isRIND_congr
#print axioms mem_reifiers_congr
#print axioms reifiers_perm

end L4Factoidal.OWL.Mapping
