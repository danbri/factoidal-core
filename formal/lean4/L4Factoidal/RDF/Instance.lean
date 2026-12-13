/-
RDF 1.1 Semantics §§4–5.3, instance and interpolation.
https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/#simpleentailment

The substitution relation is independent of instance search, datatypes
and the entailment regimes. Triple terms add one recursive case on the
shared syntax. Graph membership here is insensitive to list order and
duplicates. The executable equivalence lives in EntailmentSimpleSpec.
-/
import L4Factoidal.RDF.GraphDenotation

namespace L4Factoidal.RDF

/-! ## Instance mappings

A mapping from blank-node labels to terms. Total, which loses nothing:
the specification's "some or all of the blank nodes" is covered because
a mapping may send a label to its own blank node, and `fun b => .bnode b`
is then the identity instance. -/

abbrev BnodeSubst := BNodeId → Term

/-- A subject seen as a term. Injective, with the subject-eligible
terms as its image (RDF 1.1 Concepts §3.1: a subject is an IRI or a
blank node). -/
def subjTerm : Subject → Term
  | .iri i => .iri i
  | .bnode b => .bnode b

/-- `Term.toSubject?` and `subjTerm` are inverse where the first
succeeds. The generalized-RDF side condition of several rule rows
arrives as a `toSubject?` success while the specification states it as
a `subjTerm` equation; this is the bridge. -/
theorem subjTerm_of_toSubject? : ∀ {t : Term} {s : Subject},
    t.toSubject? = some s → subjTerm s = t
  | .iri _, _, h => by simp [Term.toSubject?] at h; subst h; rfl
  | .bnode _, _, h => by simp [Term.toSubject?] at h; subst h; rfl
  | .literal _, _, h => by simp [Term.toSubject?] at h
  | .tripleTerm _ _ _, _, h => by simp [Term.toSubject?] at h

/-- `gs` is the result of replacing the blank nodes of `ps` by `M`, in
subject position: an IRI is not a blank node so it is unchanged; a
blank node `b` becomes `M b`, and that is the subject `gs` exactly when
`M b` is `gs`'s term form. -/
def SubjInst (m : BnodeSubst) : Subject → Subject → Prop
  | .iri i, gs => gs = .iri i
  | .bnode b, gs => m b = subjTerm gs

/-- The same in term (object) position, one clause per term kind. A
literal is replaced by the SAME literal term. A triple term carries
ordinary graph-scoped blank nodes at every depth, so substitution
recurses through it and the predicate IRI is unchanged. -/
def TermInst (m : BnodeSubst) : Term → Term → Prop
  | .bnode b, g => m b = g
  | .iri i, g => g = .iri i
  | .literal l, g => g = .literal l
  | .tripleTerm ps pp po, g =>
      ∃ gs go, g = .tripleTerm gs pp go ∧ SubjInst m ps gs ∧ TermInst m po go

/-- A predicate is an IRI, hence never a blank node, hence unchanged. -/
def TripleInst (m : BnodeSubst) (tb ta : Triple) : Prop :=
  tb.p = ta.p ∧ SubjInst m tb.s ta.s ∧ TermInst m tb.o ta.o

/-! ## The specification

Reading a graph as a SET of triples, "the instance of B under M is a
subgraph of A" says exactly: every triple of B, after substitution, is
a triple of A. One existential over the mapping, then a universal over
B's triples — no ordering, no multiplicity, no search. -/

def GraphDen.SimpleEntailmentSpec (a b : GraphDen) : Prop :=
  ∃ m : BnodeSubst, ∀ tb ∈ b, ∃ ta ∈ a, TripleInst m tb ta

def TermTtFree : Term → Prop
  | .iri _ => True
  | .bnode _ => True
  | .literal _ => True
  | .tripleTerm _ _ _ => False

def GraphDen.TtFree (g : GraphDen) : Prop := ∀ t ∈ g, TermTtFree t.o

/-- The literal subgraph formulation of §5.3. No choice of enumeration
for the intermediate instance is required. -/
def GraphDen.IsInstanceOf (m : BnodeSubst) (inst pat : GraphDen) : Prop :=
  (∀ tp ∈ pat, ∃ ti ∈ inst, TripleInst m tp ti) ∧
  (∀ ti ∈ inst, ∃ tp ∈ pat, TripleInst m tp ti)

theorem GraphDen.instance_subgraph {g h : GraphDen} :
    g.SimpleEntailmentSpec h ↔ ∃ m inst, inst ⊆ g ∧ GraphDen.IsInstanceOf m inst h := by
  constructor
  · rintro ⟨m, hm⟩
    let inst : GraphDen := ⟨fun t => t ∈ g ∧ ∃ u ∈ h, TripleInst m u t⟩
    refine ⟨m, inst, fun _ ht => ht.1, ?_, fun _ ht => ht.2⟩
    intro u hu
    obtain ⟨t, ht, hi⟩ := hm u hu
    exact ⟨t, ⟨ht, u, hu, hi⟩, hi⟩
  · rintro ⟨m, inst, sub, images, _⟩
    refine ⟨m, fun u hu => ?_⟩
    obtain ⟨t, ht, hi⟩ := images u hu
    exact ⟨t, sub ht, hi⟩

end L4Factoidal.RDF
