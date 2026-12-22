/-
RDF Semantics (10 February 2004), §§1.3–1.5 and 2.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

Use a common ambient type for the union of resources and properties.
IR and IP may overlap, and a property need not be a resource. Unused
elements and totalisations outside V have no effect on graph truth.
-/
import L4Factoidal.RDF.Spec2004

namespace L4Factoidal.RDF.Spec2004
open L4Factoidal.RDFS

variable {i : Interp} {v : Vocabulary} {l : Assignment i}
  {ir ip lv : i.idom → Prop} {g h : Graph2004}

/-- §1.3. The injection of plain names represents self-denotation
up to a choice of representation. Outside IP the totalised IEXT
has no pairs. Blank nodes range over resources only. -/
structure Simple (v : Vocabulary) (l : Assignment i) (ir ip lv : i.idom → Prop) : Prop where
  nonempty : ∃ x, ir x
  names : ∀ u, v.iri u → ir (i.iIri u) ∨ ip (i.iIri u)
  typed : ∀ t, v.typed t → ir (l.typed t)
  literal : ∀ x, lv x → ir x
  plain : ∀ a, v.plain a → lv (l.plain a)
  distinct : ∀ a b, v.plain a → v.plain b → l.plain a = l.plain b → a = b
  edges : ∀ p x y, i.iext p x y → ip p ∧ ir x ∧ ir y

def SimpleHolds (l : Assignment i) (ip : i.idom → Prop) (a : BnodeAssignment i.idom)
    (t : Statement) : Prop :=
  ip (i.iIri t.p) ∧ i.iext (i.iIri t.p) (denotSubject i a t.s) (l.object a t.o)

def SimpleTruth (v : Vocabulary) (l : Assignment i) (ir ip : i.idom → Prop) (g : Graph2004) : Prop :=
  v.Covers g ∧ ∃ a : BnodeAssignment i.idom, (∀ b, ir (a b)) ∧ ∀ t, g t → SimpleHolds l ip a t

abbrev Collection := Graph2004 → Prop

def SimpleEntails (σ : Syntax) (gs : Collection) (g : Graph2004) : Prop :=
  ∀ v (i : Interp) (l : Assignment i) ir ip lv, v.Valid σ → Simple v l ir ip lv →
    (∀ h, gs h → SimpleTruth v l ir ip h) → SimpleTruth v l ir ip g

theorem Simple.empty (s : Simple v l ir ip lv) : SimpleTruth v l ir ip (fun _ => False) := by
  obtain ⟨x,hx⟩ := s.nonempty
  exact ⟨fun _ h => h.elim,fun _ => x,fun _ => hx,fun _ h => h.elim⟩

theorem SimpleTruth.mono (sat : SimpleTruth v l ir ip g) (sub : h.Subset g) :
    SimpleTruth v l ir ip h := by
  obtain ⟨cov,a,ok,all⟩ := sat
  exact ⟨cov.mono sub,a,ok,fun t hit => all t (sub t hit)⟩

/-- End of §1.4. When a name appears in both predicate and subject
position, it denotes a member of the intersection. -/
theorem Simple.overlap (s : Simple v l ir ip lv) (sat : SimpleTruth v l ir ip g)
    {u p : WfIri} {x : Subject} {y z : Object} (pred : g ⟨x,u,y⟩)
    (subj : g ⟨.iri u,p,z⟩) : ir (i.iIri u) ∧ ip (i.iIri u) := by
  obtain ⟨_,a,_,all⟩ := sat
  exact ⟨(s.edges _ _ _ (all _ subj).2).2.1,(all _ pred).1⟩

/-- §3.1 puts all properties in IR and identifies IP with the
extension of rdf:Property. Forgetting these requirements recovers
a simple interpretation. -/
theorem Rdf.simple {xml : String → Option i.idom} (s : Rdf v l lv xml) :
    Simple v l (fun _ => True) (fun x => TypeOf i x rdfProperty) lv :=
  ⟨⟨i.idomWit,trivial⟩,fun _ _ => .inl trivial,fun _ _ => trivial,
    fun _ _ => trivial,s.plain,s.distinct,fun p x y h => ⟨s.properties p x y h,trivial,trivial⟩⟩

theorem simpleTruth_rdf : SimpleTruth v l (fun _ => True) (fun x => TypeOf i x rdfProperty) g ↔
    Satisfies v l g :=
  ⟨fun ⟨cov,a,_,all⟩ => ⟨cov,a,all⟩,fun ⟨cov,a,all⟩ => ⟨cov,a,fun _ => trivial,all⟩⟩

#print axioms Simple.overlap
#print axioms Rdf.simple
#print axioms simpleTruth_rdf
end L4Factoidal.RDF.Spec2004
