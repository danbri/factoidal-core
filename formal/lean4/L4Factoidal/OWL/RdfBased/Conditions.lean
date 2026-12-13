/-
OWL 2 RDF-Based Semantics, second edition, 11 December 2012, §§4–5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The shared RDF interpretation reduct supplies IR, IEXT, term
denotations and truth for a set of triples under a single blank-node
assignment. These conditions have no dependency on a reader, index or
rule engine. A list here represents the ordered values of one
sequence. A sequence head may admit multiple readings.

The Cond* predicates retain the original names of selected consequences
of the tables. Many give just one implication. PilotTableConditions
states both directions, including property and class membership, for
the five rows used in OwlRlPilotConditions. These five rows do not
supply a datatype map, the rest of §5, or full OWL 2 entailment.
-/
import L4Factoidal.RDF.Interpretation
import L4Factoidal.OWL.RLCollection

namespace L4Factoidal.OWL

open L4Factoidal.RDF
open L4Factoidal.OWL.RL

/-! ## Semantic sequences

OWL 2 RDF-Based Semantics §5, sequence expressions. "s is a sequence of a₁ … aₙ over IR"
when there are l₁ … lₙ with l₁ = s, `⟨lₖ, aₖ⟩ ∈ IEXT(I(rdf:first))`,
`⟨lₖ, lₖ₊₁⟩ ∈ IEXT(I(rdf:rest))`, and lₙ₊₁ = I(rdf:nil). The element
list is the induction handle. -/

def SeqIs (i : Interp) : i.idom → List i.idom → Prop
  | l, [] => l = i.iIri rdfNil
  | l, x :: rest =>
      ∃ l' : i.idom, i.iext (i.iIri rdfFirst) l x ∧
        i.iext (i.iIri rdfRest) l l' ∧ SeqIs i l' rest

/-! ## RDFS-level conditions

RDF 1.1 Semantics §9, identically present in OWL 2 RDF-Based Semantics
Table 5.8. -/

/-- `rdfs:domain`: if `⟨p, c⟩ ∈ IEXT(I(rdfs:domain))` and
`⟨x, y⟩ ∈ IEXT(p)` then `x ∈ ICEXT(c)`. -/
def CondDomain (i : Interp) : Prop :=
  ∀ p c x y : i.idom, i.iext (i.iIri rdfsDomain) p c → i.iext p x y → icext i x c

/-- `rdfs:range`, the dual: the OBJECT falls in the class. -/
def CondRange (i : Interp) : Prop :=
  ∀ p c x y : i.idom, i.iext (i.iIri rdfsRange) p c → i.iext p x y → icext i y c

def CondDomainSubclass (i : Interp) : Prop :=
  ∀ p c1 c2 : i.idom, i.iext (i.iIri rdfsDomain) p c1 →
    i.iext (i.iIri rdfsSubClassOf) c1 c2 → i.iext (i.iIri rdfsDomain) p c2

def CondRangeSubclass (i : Interp) : Prop :=
  ∀ p c1 c2 : i.idom, i.iext (i.iIri rdfsRange) p c1 →
    i.iext (i.iIri rdfsSubClassOf) c1 c2 → i.iext (i.iIri rdfsRange) p c2

def CondDomainSubprop (i : Interp) : Prop :=
  ∀ p1 p2 c : i.idom, i.iext (i.iIri rdfsSubPropertyOf) p1 p2 →
    i.iext (i.iIri rdfsDomain) p2 c → i.iext (i.iIri rdfsDomain) p1 c

def CondRangeSubprop (i : Interp) : Prop :=
  ∀ p1 p2 c : i.idom, i.iext (i.iIri rdfsSubPropertyOf) p1 p2 →
    i.iext (i.iIri rdfsRange) p2 c → i.iext (i.iIri rdfsRange) p1 c

/-! ## Equality

Table 5.9. `IEXT(I(owl:sameAs)) = { ⟨x, y⟩ | x = y }`. Stated as the
full iff — both directions are exactly what the table asserts. -/

def CondSameAsIdentity (i : Interp) : Prop :=
  ∀ x y : i.idom, i.iext (i.iIri owlSameAs) x y ↔ x = y

def CondSameAsReflexive (i : Interp) : Prop :=
  ∀ x : i.idom, i.iext (i.iIri owlSameAs) x x

/-- `owl:differentFrom` states DISTINCTNESS, which is symmetric in its
two arguments, so the relation the table defines is symmetric. -/
def CondDifferentFromSymmetric (i : Interp) : Prop :=
  ∀ x y : i.idom, i.iext (i.iIri owlDifferentFrom) x y →
    i.iext (i.iIri owlDifferentFrom) y x

/-! ## Property characteristics — Table 5.13 -/

def CondSymmetric (i : Interp) : Prop :=
  ∀ p x y : i.idom, icext i p (i.iIri owlSymmetricProperty) →
    i.iext p x y → i.iext p y x

def CondTransitive (i : Interp) : Prop :=
  ∀ p x y z : i.idom, icext i p (i.iIri owlTransitiveProperty) →
    i.iext p x y → i.iext p y z → i.iext p x z

def CondFunctional (i : Interp) : Prop :=
  ∀ p x y z : i.idom, icext i p (i.iIri owlFunctionalProperty) →
    i.iext p x y → i.iext p x z → y = z

/-- Table 5.12. An inverse assertion makes the two extensions
converses. This implication omits the recognition of inverses from
their extensions. -/
def CondInverseOf (i : Interp) : Prop :=
  ∀ p q x y : i.idom, i.iext (i.iIri owlInverseOf) p q →
    (i.iext p x y ↔ i.iext q y x)

def CondInverseOfSymmetric (i : Interp) : Prop :=
  ∀ p q : i.idom, i.iext (i.iIri owlInverseOf) p q →
    i.iext (i.iIri owlInverseOf) q p

def CondPropertyDisjointWithSymmetric (i : Interp) : Prop :=
  ∀ x y : i.idom, i.iext (i.iIri owlPropertyDisjointWith) x y →
    i.iext (i.iIri owlPropertyDisjointWith) y x

/-! ## Class relations — Tables 5.4, 5.8 and 5.9 -/

def CondEquivalentClass (i : Interp) : Prop :=
  ∀ c d : i.idom, i.iext (i.iIri owlEquivalentClass) c d →
    i.iext (i.iIri rdfsSubClassOf) c d ∧ i.iext (i.iIri rdfsSubClassOf) d c

def CondEquivalentProperty (i : Interp) : Prop :=
  ∀ p q : i.idom, i.iext (i.iIri owlEquivalentProperty) p q →
    i.iext (i.iIri rdfsSubPropertyOf) p q ∧ i.iext (i.iIri rdfsSubPropertyOf) q p

def CondEquivalentClassSymmetric (i : Interp) : Prop :=
  ∀ x y : i.idom, i.iext (i.iIri owlEquivalentClass) x y →
    i.iext (i.iIri owlEquivalentClass) y x

def CondEquivalentPropertySymmetric (i : Interp) : Prop :=
  ∀ p q : i.idom, i.iext (i.iIri owlEquivalentProperty) p q →
    i.iext (i.iIri owlEquivalentProperty) q p

/-- The converse of `CondEquivalentClass`: mutual subclass makes two
classes equivalent, since the table states equality of class
extensions. -/
def CondMutualSubclassEquivalent (i : Interp) : Prop :=
  ∀ c d : i.idom, i.iext (i.iIri rdfsSubClassOf) c d →
    i.iext (i.iIri rdfsSubClassOf) d c → i.iext (i.iIri owlEquivalentClass) c d

def CondMutualSubpropertyEquivalent (i : Interp) : Prop :=
  ∀ p q : i.idom, i.iext (i.iIri rdfsSubPropertyOf) p q →
    i.iext (i.iIri rdfsSubPropertyOf) q p →
    i.iext (i.iIri owlEquivalentProperty) p q

def CondDisjointWithSymmetric (i : Interp) : Prop :=
  ∀ x y : i.idom, i.iext (i.iIri owlDisjointWith) x y →
    i.iext (i.iIri owlDisjointWith) y x

def CondComplementOfDisjoint (i : Interp) : Prop :=
  ∀ x y : i.idom, i.iext (i.iIri owlComplementOf) x y →
    i.iext (i.iIri owlDisjointWith) x y ∧ i.iext (i.iIri owlDisjointWith) y x

def CondComplementOfSymmetric (i : Interp) : Prop :=
  ∀ x y : i.idom, i.iext (i.iIri owlComplementOf) x y →
    i.iext (i.iIri owlComplementOf) y x

def CondRestrictionSubclassOfClass (i : Interp) : Prop :=
  ∀ x : i.idom, icext i x (i.iIri owlRestriction) → icext i x (i.iIri owlClass)

/-! ## Sequence-indexed conditions -/

/-- `owl:oneOf` — Table 5.5. Every listed member is in the class
extension. The forward half is what the rule needs. -/
def CondOneOf (i : Interp) : Prop :=
  ∀ (c l : i.idom) (elems : List i.idom), i.iext (i.iIri owlOneOf) c l →
    SeqIs i l elems → ∀ x ∈ elems, icext i x c

def CondIntersectionOf (i : Interp) : Prop :=
  ∀ (c l : i.idom) (elems : List i.idom) (x : i.idom),
    i.iext (i.iIri owlIntersectionOf) c l → SeqIs i l elems →
    icext i x c → ∀ ci ∈ elems, icext i x ci

def CondUnionOf (i : Interp) : Prop :=
  ∀ (c l : i.idom) (elems : List i.idom) (ci : i.idom),
    i.iext (i.iIri owlUnionOf) c l → SeqIs i l elems →
    ci ∈ elems → i.iext (i.iIri rdfsSubClassOf) ci c

/-- A property chain composed with ITSELF makes the property
transitive — the specialisation of the chain row to Q = P₁ = P₂. -/
def CondChain2Transitive (i : Interp) : Prop :=
  ∀ p l : i.idom, i.iext (i.iIri owlPropertyChainAxiom) p l →
    SeqIs i l [p, p] → icext i p (i.iIri owlTransitiveProperty)

/-- The GENERAL two-hop chain, with the three properties unconstrained
by each other. Distinct from the row above, which is its
self-composition case. -/
def CondChain2Compose (i : Interp) : Prop :=
  ∀ q l p1 p2 x y z : i.idom, i.iext (i.iIri owlPropertyChainAxiom) q l →
    SeqIs i l [p1, p2] → i.iext p1 x y → i.iext p2 y z → i.iext q x z

def CondHasKey (i : Interp) : Prop :=
  ∀ (c l x y : i.idom) (pterms : List i.idom),
    i.iext (i.iIri owlHasKey) c l → SeqIs i l pterms →
    icext i x c → icext i y c →
    (∀ p ∈ pterms, ∃ v : i.idom, i.iext p x v ∧ i.iext p y v) →
    x = y

/-! ## Restrictions — Table 5.6 -/

/-- `owl:hasValue`. Stated as the full iff: cls-hv1 reads the forward
direction and cls-hv2 the backward one, so one condition serves both
rules and weakening it would leave cls-hv2 unlicensed. -/
def CondHasValue (i : Interp) : Prop :=
  ∀ x p v u : i.idom, i.iext (i.iIri owlOnProperty) x p →
    i.iext (i.iIri owlHasValue) x v → (icext i u x ↔ i.iext p u v)

/-- The forward implication of Table 5.6 for a single property.
The table gives equality with the class of subjects satisfying the
universal constraint. -/
def CondAllValuesFrom (i : Interp) : Prop :=
  ∀ x p d u v : i.idom, i.iext (i.iIri owlOnProperty) x p →
    i.iext (i.iIri owlAllValuesFrom) x d → icext i u x → i.iext p u v →
    icext i v d

/-! ## Five selected conditions

These are the consequences used by the original pilot. The precise
implication from the corresponding table rows is proved below. -/

def OwlRlPilotConditions (i : Interp) : Prop :=
  CondDomain i ∧ CondRange i ∧ CondSymmetric i ∧
  CondSameAsIdentity i ∧ CondOneOf i

namespace RdfBased

/-- Model-theoretic entailment relative to the pilot, including graphs
with no finite enumeration. Assignments on the two sides are independent. -/
def PilotEntails (g h : GraphDen) : Prop :=
  GraphDen.EntailsUnder OwlRlPilotConditions g h

/-- A graph-level collection witness denotes a sequence in any model
of the graph. This direction needs neither a unique reading nor a
restriction on triples whose subject is `rdf:nil`. -/
theorem collection_seqIs {i : Interp} {a : BnodeAssignment i.idom}
    {g : GraphDen} {l : Term} {es : List Term} (hg : GraphDen.HoldsAll i a g)
    (read : Collection g l es) :
    SeqIs i (denotTerm i a l) (es.map (denotTerm i a)) := by
  induction read with
  | nil => simp [SeqIs, denotTerm]
  | @cons n e tail rest hf hr _ ih =>
    have subject : denotTerm i a n.toTerm = denotSubject i a n := by cases n <;> rfl
    rw [subject]
    exact ⟨denotTerm i a tail, hg _ hf, hg _ hr, ih⟩

/-- Enumerating a resource gives a type assertion. The same assignment
is used for every blank node across the declaration, list and result. -/
theorem oneOf_entails {g : GraphDen} {c member : Subject} {l : Term}
    (decl : (⟨c, owlOneOf, l⟩ : Triple) ∈ g)
    (read : Collection.Contains g l member.toTerm) :
    PilotEntails g {⟨member, rdfType, c.toTerm⟩} := by
  rintro i ⟨_, _, _, _, oneOf⟩ ⟨a, hg⟩
  obtain ⟨es, seq, hm⟩ := read
  refine ⟨a, ?_⟩
  intro t ht
  rw [(GraphDen.mem_singleton _ _).mp ht]
  have mem := oneOf _ _ _ (hg _ decl) (collection_seqIs hg seq)
    _ (List.mem_map_of_mem hm)
  cases c <;> cases member <;> exact mem

/-- The full clauses for these five rows only. In the reduct, IP and
IC are the class extensions of rdf:Property and rdfs:Class (§4.4).
The enumeration clause is the resource row of Table 5.5. -/
structure PilotTableConditions (i : Interp) : Prop where
  /-- Table 5.8. -/
  domain : ∀ p c, i.iext (i.iIri rdfsDomain) p c ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ icext i c (i.iIri RDFS.rdfsClass) ∧
    ∀ x y, i.iext p x y → icext i x c
  /-- Table 5.8. -/
  range : ∀ p c, i.iext (i.iIri rdfsRange) p c ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ icext i c (i.iIri RDFS.rdfsClass) ∧
    ∀ x y, i.iext p x y → icext i y c
  /-- Table 5.13. -/
  symmetric : ∀ p, icext i p (i.iIri owlSymmetricProperty) ↔
    icext i p (i.iIri RDFS.rdfProperty) ∧ ∀ x y, i.iext p x y → i.iext p y x
  /-- Table 5.9. -/
  sameAs : CondSameAsIdentity i
  /-- Table 5.5. Includes zero members and every reading of a head. -/
  oneOf : ∀ c l es, SeqIs i l es → (i.iext (i.iIri owlOneOf) c l ↔
    icext i c (i.iIri RDFS.rdfsClass) ∧ ∀ x, icext i x c ↔ x ∈ es)

theorem PilotTableConditions.pilot {i : Interp} (h : PilotTableConditions i) :
    OwlRlPilotConditions i :=
  ⟨fun p c x y hd => ((h.domain p c).mp hd).2.2 x y,
   fun p c x y hr => ((h.range p c).mp hr).2.2 x y,
   fun p x y hs => ((h.symmetric p).mp hs).2 x y,
   h.sameAs,
   fun c l es hd seq x hm => (((h.oneOf c l es seq).mp hd).2 x).mpr hm⟩

theorem PilotEntails.under_tables {g h : GraphDen} (ent : PilotEntails g h) :
    GraphDen.EntailsUnder PilotTableConditions g h :=
  fun i tables => ent i tables.pilot

/-- The two directions of the enumeration row force any two readings
of an asserted enumeration to have the same set of denoted values. -/
theorem PilotTableConditions.enumeration_ext {i : Interp}
    (h : PilotTableConditions i) {c l : i.idom} {xs ys : List i.idom}
    (decl : i.iext (i.iIri owlOneOf) c l) (left : SeqIs i l xs) (right : SeqIs i l ys) :
    ∀ x, x ∈ xs ↔ x ∈ ys :=
  fun x => (((h.oneOf c l xs left).mp decl).2 x).symm.trans
    (((h.oneOf c l ys right).mp decl).2 x)

#print axioms collection_seqIs
#print axioms oneOf_entails
#print axioms PilotEntails.under_tables
#print axioms PilotTableConditions.enumeration_ext

end RdfBased

/-! ## Witnesses for the pilot -/

/-- The one-element interpretation with an everywhere-true IEXT. -/
def trivialInterp : Interp :=
  { idom := Unit, idomWit := (), iIri := fun _ => (), iLit := fun _ => (),
    iTt := fun _ _ _ => (), iext := fun _ _ _ => True }

theorem trivial_satisfies_pilot : OwlRlPilotConditions trivialInterp := by
  refine ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial,
          fun _ _ _ _ _ => trivial, fun x y => ?_, fun _ _ _ _ _ _ _ => trivial⟩
  constructor
  · intro _; rfl
  · intro _; trivial

/-- Non-triviality needs its own shape, and the reason is worth
recording: `CondSameAsIdentity` is an IFF, so an interpretation whose
IEXT relates everything fails it. The pilot's separating interpretation
therefore makes IEXT of the resource `owl:sameAs` denotes exactly the
diagonal and lets every other resource relate everything — which in
turn needs `owl:sameAs` to denote something no other IRI denotes. That
is the only place two IRIs have to be told apart. -/
def separatingInterp : Interp :=
  { idom := Bool, idomWit := true
  , iIri := fun a => a != owlSameAs
  , iLit := fun _ => true
  , iTt := fun _ _ _ => true
  , iext := fun p x y => p = true ∨ x = y }

theorem separating_satisfies_pilot : OwlRlPilotConditions separatingInterp := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p c x y _ _; exact Or.inl (by simp [separatingInterp]; decide)
  · intro p c x y _ _; exact Or.inl (by simp [separatingInterp]; decide)
  · intro p x y _ hxy
    rcases hxy with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  · intro x y
    constructor
    · rintro (h | h)
      · exact absurd h (by simp [separatingInterp])
      · exact h
    · intro h; exact Or.inr h
  · intro c l elems _ _ x _; exact Or.inl (by simp [separatingInterp]; decide)

/-- A graph the separating interpretation does NOT satisfy: its
predicate is `owl:sameAs`, whose IEXT is the diagonal, and its subject
and object denote different resources precisely because `owl:sameAs` is
the one IRI told apart. -/
def unsatTriple : Triple :=
  ⟨.iri ⟨"http://e.org/s", by decide⟩, owlSameAs, .iri owlSameAs⟩

namespace RdfBased

theorem separating_rejects : ¬ GraphDen.Satisfies separatingInterp {unsatTriple} := by
  rintro ⟨a, ha⟩
  have h := ha unsatTriple ((GraphDen.mem_singleton _ _).mpr rfl)
  simp [TripleHolds, denotSubject, denotTerm, separatingInterp, unsatTriple] at h
  exact absurd h (by decide)

theorem pilot_not_everything : ¬ PilotEntails ∅ {unsatTriple} := by
  intro h
  exact separating_rejects (h separatingInterp separating_satisfies_pilot
    ⟨fun _ => true, fun t hm => absurd hm (GraphDen.notMem_empty t)⟩)


/-! ## Boundaries of the five rows

The rows are consistent and still leave much unconstrained. In the
witness below only owl:sameAs has a nonempty extension. The five rows
alone impose no vocabulary typing or datatype conditions, so this
witness makes no claim of being a full RDF-Based interpretation. -/

private def sparseInterp : Interp :=
  { idom := Bool, idomWit := true
    iIri := fun a => a == owlSameAs
    iLit := fun _ => false
    iTt := fun _ _ _ => false
    iext := fun p x y => p = true ∧ x = y }

private theorem sparse_tables : PilotTableConditions sparseInterp := by
  have ty : sparseInterp.iIri rdfType ≠ true := by simp [sparseInterp]; decide
  have dom : sparseInterp.iIri rdfsDomain ≠ true := by simp [sparseInterp]; decide
  have rng : sparseInterp.iIri rdfsRange ≠ true := by simp [sparseInterp]; decide
  have one : sparseInterp.iIri owlOneOf ≠ true := by simp [sparseInterp]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p c
    exact ⟨fun h => False.elim (dom h.1), fun h => False.elim (ty h.1.1)⟩
  · intro p c
    exact ⟨fun h => False.elim (rng h.1), fun h => False.elim (ty h.1.1)⟩
  · intro p
    exact ⟨fun h => False.elim (ty h.1), fun h => False.elim (ty h.1.1)⟩
  · intro x y
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · intro c l es _
    exact ⟨fun h => False.elim (one h.1), fun h => False.elim (ty h.1.1)⟩

theorem pilot_tables_not_everything :
    ¬ GraphDen.EntailsUnder PilotTableConditions ∅ {unsatTriple} := by
  intro ent
  obtain ⟨a, ha⟩ := ent sparseInterp sparse_tables
    ⟨fun _ => true, fun t hm => absurd hm (GraphDen.notMem_empty t)⟩
  have h := ha unsatTriple ((GraphDen.mem_singleton _ _).mpr rfl)
  exact absurd h.2 (by change (false : Bool) ≠ true; decide)

/-- A member of the empty enumeration violates Table 5.5. The original
pilot, which requires just that every listed element is a member,
admits a model of the same graph. This separates the two entailments. -/
theorem pilot_tables_strict :
    ∃ g h, GraphDen.EntailsUnder PilotTableConditions g h ∧ ¬ PilotEntails g h := by
  let decl : Triple := ⟨.iri owlThing, owlOneOf, .iri rdfNil⟩
  let mem : Triple := ⟨.iri owlThing, rdfType, .iri owlThing⟩
  let g : GraphDen := {decl} ∪ {mem}
  refine ⟨g, {unsatTriple}, ?_, ?_⟩
  · rintro i tables ⟨a, hg⟩
    have eq := tables.oneOf (i.iIri owlThing) (i.iIri rdfNil) []
      (by simp [SeqIs])
    have hm := ((eq.mp (hg decl (by simp [g]))).2 (i.iIri owlThing)).mp
      (hg mem (by simp [g]))
    exact False.elim (List.not_mem_nil hm)
  · intro ent
    apply separating_rejects
    refine ent separatingInterp separating_satisfies_pilot ⟨fun _ => true, ?_⟩
    intro t ht
    simp only [g, GraphDen.mem_union, GraphDen.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl (rfl)
    · exact Or.inl (rfl)

#print axioms pilot_tables_not_everything
#print axioms pilot_tables_strict

end RdfBased
end L4Factoidal.OWL
