/-
OWL 2 RDF-Based Semantics (2012), §5, Tables 5.8, 5.11 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Law schema for every nonempty finite sequence, together with the
empty, singleton and repeated-property cases. A sequence need only
be one reading of its head. Its cells can coincide, have other first
or rest values, and need no explicit rdf:List typing.
-/
import L4Factoidal.OWL.RdfBased.ResourceLaw
import L4Factoidal.OWL.RdfBased.PropertyConsequences

namespace L4Factoidal.OWL.RdfBased.ChainLaws
open L4Factoidal.RDF RL ResourceLaw PropertyConsequences

variable {i : RDF.Interp} {p : Parameters i}

private abbrev chain (q s : Symbol) : Atom := ⟨q,.iri owlPropertyChainAxiom,s⟩
private abbrev first (s q : Symbol) : Atom := ⟨s,.iri rdfFirst,q⟩
private abbrev rest (s t : Symbol) : Atom := ⟨s,.iri rdfRest,t⟩
private abbrev nil : Symbol := .iri rdfNil
private abbrev reflexive (q : Symbol) : Atom := ⟨q,.iri rdfType,.iri owlReflexiveProperty⟩
private abbrev transitive (q : Symbol) : Atom := ⟨q,.iri rdfType,.iri owlTransitiveProperty⟩
private abbrev sub (q r : Symbol) : Atom := ⟨q,.iri rdfsSubPropertyOf,r⟩

/-- The arguments are a sequence cell and the two path endpoints.
Variables 0–3 are reserved for the outer law. Each extra step adds
a property, a cell, and an intermediate resource. -/
private def path : Nat → Symbol → Symbol → Symbol → List Atom
  | 0, s, x, y => [first s e,rest s nil,⟨x,e,y⟩]
  | n+1, s, x, y =>
    let q := Symbol.var (5 + 3 * n)
    let t := Symbol.var (6 + 3 * n)
    let z := Symbol.var (7 + 3 * n)
    first s q :: rest s t :: ⟨x,q,z⟩ :: path n t z y

private theorem path_sound (ρ : Nat → i.idom) (goal : Prop)
    (n : Nat) (s x y : Symbol)
    (finish : ∀ qs, SeqIs i (s.value i ρ) qs →
      PropertyPath i qs (x.value i ρ) (y.value i ρ) → goal) :
    Implies i ρ goal (path n s x y) := by
  induction n generalizing s x with
  | zero =>
    intro hd tl edge
    exact finish [ρ 4] ⟨_,hd,tl,rfl⟩ ⟨_,edge,rfl⟩
  | succ n ih =>
    intro hd tl edge
    apply ih
    intro qs seq tail
    exact finish (ρ (5 + 3 * n) :: qs) ⟨_,hd,tl,seq⟩ ⟨_,edge,tail⟩

/-- Table 5.11, for n+1 ordered steps. The same property variable
occurs in the list position and in the corresponding edge. -/
def composition (n : Nat) : Law :=
  ⟨chain a b :: path n b c d,⟨c,a,d⟩,by
    intro i p h ρ ax
    apply path_sound
    intro qs seq edges
    exact ((h.properties.chain _ _ qs seq).mp ax).2.2 _ _ edges⟩

/-- For the reverse implications, the sequence must already exist.
Transitivity by itself does not create an RDF collection. -/
def special : List Law :=
  [ ⟨[chain a nil],⟨b,a,b⟩,by
      intro i p h ρ ax
      exact ((h.properties.chain _ _ [] rfl).mp ax).2.2 _ _ rfl⟩,
    ⟨[chain a nil],reflexive a,by
      intro i p h ρ ax
      exact (h.properties.emptyChain_iff _).mp ax⟩,
    ⟨[reflexive a],chain a nil,by
      intro i p h ρ refl
      exact (h.properties.emptyChain_iff _).mpr refl⟩,
    ⟨[chain a b,first b c,rest b nil],sub c a,by
      intro i p h ρ ax hd tl
      exact (singleton_iff h (s := ρ 1) (q := ρ 2) ⟨_,hd,tl,rfl⟩).mp ax⟩,
    ⟨[sub c a,first b c,rest b nil],chain a b,by
      intro i p h ρ inc hd tl
      exact (singleton_iff h (s := ρ 1) (q := ρ 2) ⟨_,hd,tl,rfl⟩).mpr inc⟩,
    ⟨[chain a b,first b a,rest b c,first c a,rest c nil],transitive a,by
      intro i p h ρ ax fst next snd last
      exact (h.properties.selfChain_iff (p := ρ 0) (s := ρ 1)
        ⟨_,fst,next,_,snd,last,rfl⟩).mp ax⟩,
    ⟨[transitive a,first b a,rest b c,first c a,rest c nil],chain a b,by
      intro i p h ρ tr fst next snd last
      exact (h.properties.selfChain_iff (p := ρ 0) (s := ρ 1)
        ⟨_,fst,next,_,snd,last,rfl⟩).mpr tr⟩ ]

#print axioms composition
#print axioms special
end L4Factoidal.OWL.RdfBased.ChainLaws
