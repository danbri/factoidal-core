/-
Positive RDF-Based entailment for two-element enumerations and binary
disjoint unions. The search only instantiates laws of the normative
tables. In particular it does not assume that additional sequences,
class resources or restrictions must exist.
-/
import L4Factoidal.OWL.RdfBased.NominalLaws
import L4Factoidal.OWL.RdfBased.LawSearch

namespace L4Factoidal.OWL.RdfBased.NominalCheck
open L4Factoidal.RDF RL ResourceLaw NominalLaws
open SharedRestrictionCheck (resourceOnly graph2004)

private abbrev isa (x y : Symbol) : Atom := ⟨x,.iri rdfType,y⟩
private abbrev pairBody (q : WfIri) : List Atom :=
  [⟨b,.iri q,c⟩,⟨c,.iri rdfFirst,e⟩,⟨c,.iri rdfRest,d⟩,
    ⟨d,.iri rdfFirst,f⟩,⟨d,.iri rdfRest,.iri rdfNil⟩]

private abbrev onRange (kind : WfIri) :=
  isa a (.iri kind) :: ⟨a,.iri rdfsRange,b⟩ ::
    (pairBody owlOneOf ++ [⟨e,a,e⟩,⟨f,a,f⟩])

private abbrev exceptFor (excluded : Symbol) :=
  pairBody VocabularyTables.owlDisjointUnionOf ++
    [isa g b,isa g k,⟨k,.iri owlComplementOf,excluded⟩]

/-- Match a complete sequence of length two. The two name variables
may have the same denotation. In a disjoint union, either position
can be the class excluded by the complement assertion. -/
def laws : List Law :=
  [ ⟨onRange owlInverseFunctionalProperty,isa a (.iri owlSymmetricProperty),by
      intro i p h ρ inv rng edge hd next snd last l r
      have seq : SeqIs i (ρ 2) [ρ 4,ρ 5] := ⟨_,hd,next,_,snd,last,rfl⟩
      exact (pair h rng edge seq l r).symmetric h.properties inv⟩,
    ⟨onRange owlSymmetricProperty,isa a (.iri owlTransitiveProperty),by
      intro i p h ρ sym rng edge hd next snd last l r
      have seq : SeqIs i (ρ 2) [ρ 4,ρ 5] := ⟨_,hd,next,_,snd,last,rfl⟩
      exact (pair h rng edge seq l r).transitive h.properties sym⟩,
    ⟨onRange owlInverseFunctionalProperty,⟨a,.iri rdfsDomain,b⟩,by
      intro i p h ρ inv rng edge hd next snd last l r
      have seq : SeqIs i (ρ 2) [ρ 4,ρ 5] := ⟨_,hd,next,_,snd,last,rfl⟩
      exact (pair h rng edge seq l r).domain h inv
        (OneOfLaws.enumeration h.boolean seq edge) (fun {_} mem => mem)⟩,
    ⟨onRange owlInverseFunctionalProperty ++ [⟨g,a,k⟩],⟨g,.iri owlSameAs,k⟩,by
      intro i p h ρ inv rng edge hd next snd last l r hit
      have seq : SeqIs i (ρ 2) [ρ 4,ρ 5] := ⟨_,hd,next,_,snd,last,rfl⟩
      exact (h.relations.sameAs _ _).mpr
        ((pair h rng edge seq l r).diagonal h.properties inv _ _ hit)⟩,
    ⟨exceptFor f,isa g e,by
      intro i p h ρ edge hd next snd last mem outside comp
      have seq : SeqIs i (ρ 2) [ρ 4,ρ 5] := ⟨_,hd,next,_,snd,last,rfl⟩
      exact (select_pair h seq edge mem comp outside).1 rfl⟩,
    ⟨exceptFor e,isa g f,by
      intro i p h ρ edge hd next snd last mem outside comp
      have seq : SeqIs i (ρ 2) [ρ 4,ρ 5] := ⟨_,hd,next,_,snd,last,rfl⟩
      exact (select_pair h seq edge mem comp outside).2 rfl⟩ ]

private def relevant (t : Triple) :=
  t.p == owlOneOf || t.p == VocabularyTables.owlDisjointUnionOf

def check (xs ys : List Triple) : Bool :=
  xs.any relevant && ResourceLaw.check laws xs ys

variable {xs xs' ys ys' : List Triple}

theorem check_congr (source : ∀ t, t ∈ xs ↔ t ∈ xs') (target : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check xs ys = check xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,List.any_eq_true,source,
    ResourceLaw.check_congr laws source target]

theorem entails {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    (ok : check xs ys = true) (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy) :=
  ResourceLaw.entails D multiple (laws := laws) (Bool.and_eq_true_iff.mp ok).2 hx hy

#print axioms laws
#print axioms check_congr
#print axioms entails
end L4Factoidal.OWL.RdfBased.NominalCheck
