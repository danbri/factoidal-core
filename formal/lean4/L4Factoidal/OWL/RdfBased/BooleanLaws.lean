/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4, 5.8 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Consequences for arbitrary readings, including the empty sequence.
The map from operands to resources may identify different operands.
Neither unique names nor sequence comprehension is required.
-/
import L4Factoidal.OWL.RdfBased.BooleanTables
import L4Factoidal.OWL.RdfBased.RelationTables

namespace L4Factoidal.OWL.RdfBased.BooleanLaws
open L4Factoidal.RDF RL

/-- Table 5.8 requires both class typings as well as containment. -/
structure Inclusion (i : Interp) (a b : i.idom) : Prop where
  source : icext i a (i.iIri RDFS.rdfsClass)
  target : icext i b (i.iIri RDFS.rdfsClass)
  member : ∀ x, icext i x a → icext i x b

variable {α : Type} {i : Interp} {a b s : i.idom}

theorem Inclusion.subclass (ab : Inclusion i a b) (r : RelationTables i) :
    i.iext (i.iIri rdfsSubClassOf) a b :=
  (r.subClassOf a b).mpr ⟨ab.source,ab.target,ab.member⟩

theorem Inclusion.equivalent (ab : Inclusion i a b) (ba : Inclusion i b a)
    (r : RelationTables i) : i.iext (i.iIri owlEquivalentClass) a b :=
  (r.equivalentClass a b).mpr ⟨ab.source,ab.target,fun x => ⟨ab.member x,ba.member x⟩⟩

structure Intersection (i : Interp) (f : α → i.idom) (z : i.idom) (cs : List α) : Prop where
  typed : icext i z (i.iIri RDFS.rdfsClass)
  operands : ∀ c ∈ cs, icext i (f c) (i.iIri RDFS.rdfsClass)
  member : ∀ x, icext i x z ↔ ∀ c ∈ cs, icext i x (f c)

structure Union (i : Interp) (f : α → i.idom) (z : i.idom) (cs : List α) : Prop where
  typed : icext i z (i.iIri RDFS.rdfsClass)
  operands : ∀ c ∈ cs, icext i (f c) (i.iIri RDFS.rdfsClass)
  member : ∀ x, icext i x z ↔ ∃ c ∈ cs, icext i x (f c)

variable {f : α → i.idom} {cs ds : List α} {c : α}

theorem intersection (h : BooleanTables i) (seq : SeqIs i s (cs.map f))
    (edge : i.iext (i.iIri owlIntersectionOf) a s) : Intersection i f a cs := by
  obtain ⟨typed,op,ext⟩ := (h.intersectionOf _ _ _ seq).mp edge
  exact ⟨typed,fun _ mem => op _ (List.mem_map_of_mem mem),by simpa using ext⟩

theorem union (h : BooleanTables i) (seq : SeqIs i s (cs.map f))
    (edge : i.iext (i.iIri owlUnionOf) a s) : Union i f a cs := by
  obtain ⟨typed,op,ext⟩ := (h.unionOf _ _ _ seq).mp edge
  refine ⟨typed,fun _ mem => op _ (List.mem_map_of_mem mem),fun x => ?_⟩
  rw [ext]
  constructor
  · rintro ⟨d,mem,hd⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    exact ⟨c,hc,hd⟩
  · exact fun ⟨_,mem,hd⟩ => ⟨_,List.mem_map_of_mem mem,hd⟩

theorem Intersection.operand (h : Intersection i f a cs) (mem : c ∈ cs) :
    Inclusion i a (f c) :=
  ⟨h.typed,h.operands c mem,fun x hx => (h.member x).mp hx c mem⟩

theorem Union.operand (h : Union i f a cs) (mem : c ∈ cs) :
    Inclusion i (f c) a :=
  ⟨h.operands c mem,h.typed,fun x hx => (h.member x).mpr ⟨c,mem,hx⟩⟩

/-- Removing conjuncts enlarges the class. Operand order and repetition
have no effect on membership. -/
theorem Intersection.weaken (left : Intersection i f a cs) (right : Intersection i f b ds)
    (sub : ds ⊆ cs) : Inclusion i a b :=
  ⟨left.typed,right.typed,fun x hx => (right.member x).mpr fun c mem =>
    (left.member x).mp hx c (sub mem)⟩

/-- Adding disjuncts enlarges the class. It does not permit selection
of an individual disjunct from membership of the union. -/
theorem Union.widen (left : Union i f a cs) (right : Union i f b ds)
    (sub : cs ⊆ ds) : Inclusion i a b := by
  refine ⟨left.typed,right.typed,fun x hx => (right.member x).mpr ?_⟩
  obtain ⟨c,mem,hc⟩ := (left.member x).mp hx
  exact ⟨c,sub mem,hc⟩

#print axioms Inclusion.subclass
#print axioms Inclusion.equivalent
#print axioms intersection
#print axioms union
#print axioms Intersection.operand
#print axioms Union.operand
#print axioms Intersection.weaken
#print axioms Union.widen
end L4Factoidal.OWL.RdfBased.BooleanLaws
