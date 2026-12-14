/-
Conservative checks for a finite document reader, after Table 10.
This is an implementation policy for selecting unambiguous Table 17
matches. The parsing relation itself can offer several next steps.
-/
import L4Factoidal.OWL.MappingAxiomCheck

namespace L4Factoidal.OWL.Mapping.Axioms
open L4Factoidal.RDF

def reserved (u : Triple) : Bool :=
  u.p == owlAnnotatedSource || u.p == owlAnnotatedProperty || u.p == owlAnnotatedTarget ||
  (u.p == rdfType && (u.o == .iri owlAnnotation || u.o == .iri owlAxiom))

/-- Account for every reification link, including the type link.
Only complete frames owned by one eligible occurrence are supported.
Reject a frame with other outgoing arcs after consuming annotations. -/
def Covered (g : GraphDen) (mains : Triple → Prop) : Prop :=
  ∀ u ∈ g, reserved u = true →
    ∃ t b, mains t ∧ t ∈ g ∧ carrier t = none ∧ Reifies g owlAxiom b t ∧
      u.s = .bnode b ∧ (∀ c, Reifies g owlAxiom c t → c = b) ∧
      ∀ v ∈ g, v.s = u.s → v ∈ frame owlAxiom b t

def checkFrames (xs : List Triple) (ts : List Triple) : Bool :=
  xs.all fun u => !reserved u || ts.any fun t =>
    xs.contains t && (carrier t).isNone &&
      (reifiers xs owlAxiom t).any fun b =>
        u.s == .bnode b && (reifiers xs owlAxiom t).all (· == b) &&
        xs.all fun v => v.s != u.s || (frameList owlAxiom b t).contains v

theorem checkFrames_iff (xs ts : List Triple) :
    checkFrames xs ts = true ↔ Covered (.ofList xs) (· ∈ ts) := by
  simp only [checkFrames, Covered, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, List.contains_iff_mem,
    Option.isNone_iff_eq_none, mem_reifiers_iff, ← ofList_frameList, GraphDen.mem_ofList,
    ← Bool.not_eq_true, and_assoc]
  grind

theorem checkFrames_congr {xs ys ts us : List Triple}
    (g : GraphDen.ofList xs = GraphDen.ofList ys)
    (m : GraphDen.ofList ts = GraphDen.ofList us) : checkFrames xs ts = checkFrames ys us := by
  have same : (fun t => t ∈ ts) = (fun t => t ∈ us) :=
    funext fun _ => propext (GraphDen.ofList_eq_iff.mp m _)
  apply Bool.eq_iff_iff.mpr
  rw [checkFrames_iff, checkFrames_iff, g, same]

theorem Covered.no_orphan {g : GraphDen} {mains : Triple → Prop} (ok : Covered g mains)
    {u : Triple} (mem : u ∈ g) (key : reserved u = true) :
    ∃ t b, mains t ∧ t ∈ g ∧ Source g t (some (.bnode b)) ∧ u ∈ frame owlAxiom b t := by
  obtain ⟨t,b,h,m,c,r,_,_,all⟩ := ok u mem key
  refine ⟨t,b,h,m,?_,all u mem rfl⟩
  rw [Source, c, Via]
  exact Or.inl ⟨b,r,rfl⟩

#print axioms checkFrames_iff
#print axioms checkFrames_congr
#print axioms Covered.no_orphan

end L4Factoidal.OWL.Mapping.Axioms
