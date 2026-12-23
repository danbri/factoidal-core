/-
OWL 2 Mapping to RDF Graphs (2012), §2 Table 1.
OWL 2 RDF-Based Semantics (2012), §§4.4–4.5 and Tables 5.4–5.6, 5.8 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Necessary conditions on a model of a mapped document. The same
interpretation and literal assignment are used throughout. A target
of an existential must meet every universal constraint on that edge.
No comprehension, finite domain or unique-name assumption is needed.
-/
import L4Factoidal.OWL.MappingForwardLists
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.ForwardLists
open L4Factoidal.RDF Spec2004 RL Mapping.ForwardLists
open Mapping.ForwardData (Document)

variable {A : Type} {D : Rdf2004.Specification A} {multiple : Bool}
    {v : Vocabulary} {i : RDF.Interp} {l : Assignment i} {p : Parameters i}
    {e : A → i.idom} {d : Document} {g : Graph2004}
    {x c q a : WfIri} {ts us ws : List Typed} {t : Typed}

def Meets (l : Assignment i) (f : BnodeAssignment i.idom) (v : Vocabulary)
    (g : Graph2004) : Prop :=
  ∀ u, g u → v.CoversStatement u ∧ Holds l f u

/-- Keep one blank-node assignment across all rows. In particular, the
head referred to by owl:oneOf is the head of the emitted sequence. -/
def Realises (d : Document) (v : Vocabulary) (l : Assignment i) : Prop :=
  ∃ f, ∀ k, Has d k → ∃ n, Meets l f v (triples n k)

theorem realise (m : Maps d g) (h : Satisfies v l g) : Realises d v l := by
  obtain ⟨cover,f,sat⟩ := h
  refine ⟨f,fun k hk => ?_⟩
  obtain ⟨n,sub⟩ := image m hk
  exact ⟨n,fun u hu => ⟨cover u (sub _ hu),sat u (sub _ hu)⟩⟩

variable (sem : Rdf2004.Interpretation D multiple v l p e)
include sem

/-- Exact extension at the generated head.
Says: membership tests denotations of list entries. Every typed term
in the enumeration is covered by the vocabulary.
Does not say: lexical identity decides membership. -/
theorem oneOf {f : BnodeAssignment i.idom} {n : Nat → BNodeId}
    (ok : Meets l f v (enumeration n ts)) :
    (∀ t ∈ ts, v.typed t) ∧ (∀ y, icext i y (f (n 1)) ↔ y ∈ ts.map l.typed) := by
  obtain ⟨seq,covered⟩ := Mapping.TypedSequence.realise (cell := cells n) (ts := ts)
    (l := l) (f := f) (v := v) (fun u hu => ok u (.inr (.inr hu)))
  have edge := (ok _ (.inr (.inl rfl))).2.2
  exact ⟨covered,((sem.tables.boolean.oneOf _ _ _ seq).mp edge).2⟩

variable (h : Realises d v l)
include h

omit sem in
private theorem member (mem : Has d (.basic (.member x c))) :
    icext i (i.iIri x) (i.iIri c) := by
  obtain ⟨_,rows⟩ := h
  obtain ⟨_,ok⟩ := rows _ mem
  exact (ok ⟨.iri x,rdfType,.iri c⟩ rfl).2.2

theorem namedRange (mem : Has d (.basic (.member x c)))
    (univ : Has d (.basic (.allData c q a))) {y : i.idom}
    (edge : i.iext (i.iIri q) (i.iIri x) y) : icext i y (i.iIri a) := by
  obtain ⟨f,rows⟩ := h
  obtain ⟨n,ok⟩ := rows _ univ
  have sub := (ok _ (.inl rfl)).2.2
  have onP := (ok _ (.inr (.inr (.inl rfl)))).2.2
  have all := (ok _ (.inr (.inr (.inr rfl)))).2.2
  have inst := ((sem.tables.relations.subClassOf (i.iIri c) (f (n 0))).mp sub).2.2 _
    (member ⟨f,rows⟩ mem)
  exact (sem.tables.restrictions.allValues (f (n 0)) (i.iIri a) (i.iIri q)
    all onP (i.iIri x)).mp inst _ edge

theorem enumeratedRange (mem : Has d (.basic (.member x c)))
    (univ : Has d (.allList c q ts)) {y : i.idom}
    (edge : i.iext (i.iIri q) (i.iIri x) y) :
    (∀ t ∈ ts, v.typed t) ∧ y ∈ ts.map l.typed := by
  obtain ⟨f,rows⟩ := h
  obtain ⟨n,ok⟩ := rows _ univ
  have sub := (ok _ (.inl rfl)).2.2
  have onP := (ok _ (.inr (.inl (.inr (.inl rfl))))).2.2
  have all := (ok _ (.inr (.inl (.inr (.inr rfl))))).2.2
  have inst := ((sem.tables.relations.subClassOf (i.iIri c) (f (n 0))).mp sub).2.2 _
    (member ⟨f,rows⟩ mem)
  obtain ⟨cov,values⟩ := oneOf sem (f := f) (n := n) (ts := ts) (fun u hu => ok u (.inr (.inr hu)))
  exact ⟨cov,(values y).mp ((sem.tables.restrictions.allValues (f (n 0)) (f (n 1))
    (i.iIri q) all onP (i.iIri x)).mp inst _ edge)⟩

/-- The existential may be asserted directly or inherited from a class. -/
theorem required (src : Has d (.memberSome x q ts) ∨
    ∃ b, Has d (.basic (.member x b)) ∧ Has d (.someList b q ts)) :
    ∃ t ∈ ts, v.typed t ∧ i.iext (i.iIri q) (i.iIri x) (l.typed t) := by
  obtain ⟨f,rows⟩ := h
  have need : ∃ n : Nat → BNodeId, icext i (i.iIri x) (f (n 0)) ∧
      Meets l f v (Mapping.ForwardData.restriction (n 0) q owlSomeValuesFrom (.bnode (n 1))) ∧
      Meets l f v (enumeration n ts) := by
    rcases src with direct | ⟨b,mem,sub⟩
    · obtain ⟨n,ok⟩ := rows _ direct
      exact ⟨n,(ok _ (.inl rfl)).2.2,fun u hu => ok u (.inr (.inl hu)),
        fun u hu => ok u (.inr (.inr hu))⟩
    · obtain ⟨n,ok⟩ := rows _ sub
      have incl := (ok _ (.inl rfl)).2.2
      exact ⟨n,((sem.tables.relations.subClassOf (i.iIri b) (f (n 0))).mp incl).2.2 _
        (member ⟨f,rows⟩ mem),fun u hu => ok u (.inr (.inl hu)),
        fun u hu => ok u (.inr (.inr hu))⟩
  obtain ⟨n,inst,restriction,enum⟩ := need
  have onP := (restriction _ (.inr (.inl rfl))).2.2
  have someEdge := (restriction _ (.inr (.inr rfl))).2.2
  obtain ⟨y,edge,hit⟩ := (sem.tables.restrictions.someValues (f (n 0)) (f (n 1))
    (i.iIri q) someEdge onP (i.iIri x)).mp inst
  obtain ⟨covered,values⟩ := oneOf sem enum
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ((values y).mp hit)
  exact ⟨w,hw,covered w hw,edge⟩

theorem forbidden (neg : Has d (.negative q x t)) :
    v.typed t ∧ ¬ i.iext (i.iIri q) (i.iIri x) (l.typed t) := by
  obtain ⟨f,rows⟩ := h
  obtain ⟨n,ok⟩ := rows _ neg
  have src := (ok _ (.inr (.inl rfl))).2.2
  have prop := (ok _ (.inr (.inr (.inl rfl)))).2.2
  have val := ok _ (.inr (.inr (.inr rfl)))
  exact ⟨val.1.2.2,(sem.tables.properties.negativeValue (f (n 0)) (i.iIri x)
    (i.iIri q) (l.typed t) ⟨src,prop,val.2.2⟩).2⟩

/-- One target must belong to the intersection but avoid the excluded list.
Says: the two universal restrictions must agree on the same data
value, even when they spell it differently.
Does not say: an intersection of lexical forms suffices. -/
theorem overlap (mem : Has d (.basic (.member x c)))
    (left : Has d (.allList c q ts)) (right : Has d (.allList c q us))
    (outside : Has d (.outsideSome x q ws)) :
    ∃ t ∈ ts, ∃ u ∈ us, v.typed t ∧ v.typed u ∧ l.typed t = l.typed u ∧
      ∀ w ∈ ws, v.typed w ∧ l.typed t ≠ l.typed w := by
  obtain ⟨f,rows⟩ := h
  obtain ⟨n,ok⟩ := rows _ outside
  have inst := (ok _ (.inl rfl)).2.2
  have onP := (ok _ (.inr (.inl (.inr (.inl rfl))))).2.2
  have someEdge := (ok _ (.inr (.inl (.inr (.inr rfl))))).2.2
  have comp := (ok _ (.inr (.inr (.inr (.inl rfl))))).2.2
  obtain ⟨cov,values⟩ := oneOf sem (f := f) (n := n) (ts := ws)
    (fun u hu => ok u (.inr (.inr (.inr (.inr hu)))))
  obtain ⟨y,edge,hit⟩ := (sem.tables.restrictions.someValues (f (n 0)) (f (n 2))
    (i.iIri q) someEdge onP (i.iIri x)).mp inst
  have missing := sem.tables.boolean.datatypeComplement_excludes
    (z := f (n 2)) (d := f (n 1)) comp hit
  obtain ⟨lc,lm⟩ := enumeratedRange sem ⟨f,rows⟩ mem left edge
  obtain ⟨rc,rm⟩ := enumeratedRange sem ⟨f,rows⟩ mem right edge
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp lm
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp rm
  refine ⟨t,ht,u,hu,lc _ ht,rc _ hu,eq.symm,fun w hw => ⟨cov _ hw,?_⟩⟩
  intro same
  exact missing ((values _).mpr (List.mem_map.mpr ⟨w,hw,same.symm⟩))

#print axioms realise
#print axioms oneOf
#print axioms namedRange
#print axioms enumeratedRange
#print axioms required
#print axioms forbidden
#print axioms overlap
end L4Factoidal.OWL.RdfBased.ForwardLists
