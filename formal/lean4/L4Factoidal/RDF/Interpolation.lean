/-
RDF 1.1 Semantics §5.3, 25 February 2014.
https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/#simpleentailment

The interpolation lemma for arbitrary sets of triples. Neither direction
requires a finite graph, enumeration, or decision procedure.
-/
import L4Factoidal.RDF.Interpretation

namespace L4Factoidal.RDF

/-! ## The interpolation lemma, sound direction

RDF 1.1 Semantics §5.3: "G simply entails a graph E if and only if a
subgraph of G is an instance of E."

`interpolationSound` is that read as an implication from the SYNTACTIC
side: if some instance of `b` sits inside `a`, then every
interpretation satisfying `a` satisfies `b`. That is the direction a
decision procedure needs — it turns a found instance mapping into an
entailment claim.

The witness is the COMPOSED assignment: send a blank-node label through
the substitution, then take the denotation of the result. -/

def composedAssignment (i : Interp) (aa : BnodeAssignment i.idom) (m : BnodeSubst) :
    BnodeAssignment i.idom := fun l => denotTerm i aa (m l)

theorem subst_denot_subj (i : Interp) (aa : BnodeAssignment i.idom) (m : BnodeSubst)
    {ps gs : Subject} (h : SubjInst m ps gs) :
    denotSubject i (composedAssignment i aa m) ps = denotSubject i aa gs := by
  cases ps with
  | iri x => simp only [SubjInst] at h; subst h; rfl
  | bnode b =>
      simp only [SubjInst] at h
      simp only [denotSubject, composedAssignment, h, denot_subjTerm]

theorem subst_denot_term (i : Interp) (aa : BnodeAssignment i.idom) (m : BnodeSubst) :
    ∀ {pat g : Term}, TermInst m pat g →
      denotTerm i (composedAssignment i aa m) pat = denotTerm i aa g
  | .bnode b, g, h => by
      simp only [TermInst] at h
      simp only [denotTerm, composedAssignment, h]
  | .iri x, g, h => by simp only [TermInst] at h; subst h; rfl
  | .literal l, g, h => by simp only [TermInst] at h; subst h; rfl
  | .tripleTerm ps pp po, g, h => by
      obtain ⟨gs, go, rfl, hs, ho⟩ := h
      simp only [denotTerm, subst_denot_subj i aa m hs, subst_denot_term i aa m ho]

theorem subst_triple_holds (i : Interp) (aa : BnodeAssignment i.idom) (m : BnodeSubst)
    {tb ta : Triple} (hrel : TripleInst m tb ta) (h : TripleHolds i aa ta) :
    TripleHolds i (composedAssignment i aa m) tb := by
  obtain ⟨hp, hs, ho⟩ := hrel
  simp only [TripleHolds, hp, subst_denot_subj i aa m hs, subst_denot_term i aa m ho]
  exact h

namespace GraphDen

/-- **The sound direction.** A subgraph of `a` being an instance of `b`
implies that every interpretation satisfying `a` satisfies `b`. -/
theorem interpolationSound {a b : GraphDen} (h : SimpleEntailmentSpec a b) :
    SimpleEntailsMt a b := by
  obtain ⟨m, hm⟩ := h
  intro i hsat
  obtain ⟨aa, haa⟩ := hsat
  refine ⟨composedAssignment i aa m, fun tb htb => ?_⟩
  obtain ⟨ta, hta, hrel⟩ := hm tb htb
  exact subst_triple_holds i aa m hrel (haa ta hta)

/-! ## The interpolation lemma, complete direction

The converse needs the HERBRAND interpretation: domain the RDF terms,
each IRI and literal denoting itself, and a triple `⟨s, p, o⟩` of `a`
putting `⟨s-as-term, o⟩` into IEXT of `p-as-term`.

Under it "true" means "literally a triple of `a`", so an assignment
satisfying `b` IS a witnessing substitution — the existential
blank-node semantics and the instance condition become one statement.

The triple-term operation is constant. Both graphs must therefore be
triple-term-free. This lemma makes no claim about RDF 1.2 IT. -/

end GraphDen

theorem subjTerm_injective {s1 s2 : Subject} (h : subjTerm s1 = subjTerm s2) : s1 = s2 := by
  cases s1 <;> cases s2 <;> simp_all [subjTerm]

namespace GraphDen

def herbIext (a : GraphDen) (p x y : Term) : Prop :=
  ∃ t : Triple, t ∈ a ∧ p = Term.iri t.p ∧ x = subjTerm t.s ∧ y = t.o

def herbrand (a : GraphDen) : Interp :=
  { idom := Term
  , idomWit := .bnode ""
  , iIri := fun x => .iri x
  , iLit := fun l => .literal l
    -- the quarantine point: a constant, hence the triple-term-free
    -- hypothesis on both graphs
  , iTt := fun _ _ _ => .bnode ""
  , iext := herbIext a }

/-- The identity assignment: every blank node denotes itself. -/
def herbId (a : GraphDen) : BnodeAssignment (herbrand a).idom := fun l => Term.bnode l

theorem herb_denot_subj_id (a : GraphDen) (s : Subject) :
    denotSubject (herbrand a) (herbId a) s = subjTerm s := by
  cases s <;> rfl

theorem herb_denot_term_id (a : GraphDen) : ∀ {t : Term}, TermTtFree t →
    denotTerm (herbrand a) (herbId a) t = t
  | .iri _, _ => rfl
  | .bnode _, _ => rfl
  | .literal _, _ => rfl
  | .tripleTerm _ _ _, h => absurd h (by simp [TermTtFree])

/-- A graph satisfies ITSELF under its own Herbrand interpretation. -/
theorem herbrand_satisfies {a : GraphDen} (h : TtFree a) : Satisfies (herbrand a) a := by
  refine ⟨herbId a, fun t ht => ?_⟩
  simp only [TripleHolds, herb_denot_subj_id, herb_denot_term_id a (h t ht)]
  exact ⟨t, ht, rfl, rfl, rfl⟩

/-- Under the Herbrand interpretation, DENOTATION IS SUBSTITUTION: an
assignment read as a substitution relates a pattern to its own
denotation exactly as the instance relation demands. -/
theorem herb_denot_is_subj_inst {a : GraphDen} (ab : BnodeAssignment (herbrand a).idom)
    {ps gs : Subject} (h : denotSubject (herbrand a) ab ps = subjTerm gs) :
    SubjInst ab ps gs := by
  cases ps with
  | iri i =>
      have : subjTerm (Subject.iri i) = subjTerm gs := h
      exact (subjTerm_injective this).symm
  | bnode b => exact h

theorem herb_denot_is_term_inst {a : GraphDen} (ab : BnodeAssignment (herbrand a).idom) :
    ∀ {pat g : Term}, TermTtFree pat → denotTerm (herbrand a) ab pat = g →
      TermInst ab pat g
  | .bnode _, _, _, h => h
  | .iri _, _, _, h => h.symm
  | .literal _, _, _, h => h.symm
  | .tripleTerm _ _ _, _, htt, _ => absurd htt (by simp [TermTtFree])

/-- If the Herbrand interpretation of `a` satisfies `b`, the witnessing
assignment IS an instance-subgraph witness. -/
theorem herbrand_reflects {a b : GraphDen} (hsat : Satisfies (herbrand a) b)
    (htt : TtFree b) : SimpleEntailmentSpec a b := by
  obtain ⟨ab, hab⟩ := hsat
  refine ⟨ab, fun tb htb => ?_⟩
  obtain ⟨t, hta, hp, hs, ho⟩ := hab tb htb
  refine ⟨t, hta, ?_, herb_denot_is_subj_inst ab hs,
          herb_denot_is_term_inst ab (htt tb htb) ho⟩
  simpa [herbrand] using hp

/-- **The hard direction**, for triple-term-free graphs. -/
theorem interpolationComplete {a b : GraphDen} (h : SimpleEntailsMt a b)
    (hta : TtFree a) (htb : TtFree b) : SimpleEntailmentSpec a b :=
  herbrand_reflects (h (herbrand a) (herbrand_satisfies hta)) htb

/-- **The interpolation lemma of RDF 1.1 Semantics §5.3**, proved
rather than assumed: the syntactic characterisation and the
model-theoretic definition pick out the same pairs of graphs. -/
theorem interpolationLemma {a b : GraphDen} (hta : TtFree a) (htb : TtFree b) :
    SimpleEntailmentSpec a b ↔ SimpleEntailsMt a b :=
  ⟨interpolationSound, fun h => interpolationComplete h hta htb⟩

#print axioms instance_subgraph
#print axioms interpolationLemma

end GraphDen
end L4Factoidal.RDF
