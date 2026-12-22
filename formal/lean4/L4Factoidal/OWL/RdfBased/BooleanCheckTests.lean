/-
Controls for BooleanCheck. A failed guard for a proposed consequence
tests the limits of the search. It is not a countermodel.
-/
import L4Factoidal.OWL.RdfBased.BooleanCheck

namespace L4Factoidal.OWL.RdfBased.BooleanCheck.Tests
open L4Factoidal.RDF RL
open SharedRestrictionCheck (graph2004)

private def a : Subject := .iri ⟨"urn:class:a",rfl⟩
private def b : Subject := .iri ⟨"urn:class:b",rfl⟩
private def c : Subject := .iri ⟨"urn:class:c",rfl⟩
private def d : Subject := .iri ⟨"urn:class:d",rfl⟩
private def x : Subject := .iri ⟨"urn:person:x",rfl⟩
private def mem (z : Subject) : Triple := ⟨x,rdfType,z.toTerm⟩
private def sub (z w : Subject) : Triple := ⟨z,rdfsSubClassOf,w.toTerm⟩
private def equiv (z w : Subject) : Triple := ⟨z,owlEquivalentClass,w.toTerm⟩
private def decl (z : Subject) (q : WfIri) (cell : String) : Triple :=
  ⟨z,q,.bnode cell⟩
private def first (cell : String) (z : Subject) : Triple := ⟨.bnode cell,rdfFirst,z.toTerm⟩
private def next (cell tail : String) : Triple := ⟨.bnode cell,rdfRest,.bnode tail⟩
private def stop (cell : String) : Triple := ⟨.bnode cell,rdfRest,.iri rdfNil⟩
private def ab := [first "1" a,next "1" "2",first "2" b,stop "2"]
private def ba := [first "3" b,next "3" "4",first "4" a,stop "4"]
private def meet := decl c owlIntersectionOf "1" :: ab
private def join := decl c owlUnionOf "1" :: ab

-- Introduction of an intersection needs every operand for the same
-- individual. Projection applies in the other direction as well.
#guard check (mem a :: mem b :: meet) [mem c]
#guard !check (mem a :: meet) [mem c]
#guard !check (mem a :: ⟨d,rdfType,b.toTerm⟩ :: meet) [mem c]
#guard check (mem c :: meet) [mem a,mem b]
#guard check meet [sub c a,sub c b]
#guard !check meet [sub a c]

-- One disjunct suffices. The reverse projection is unavailable.
#guard check (mem a :: join) [mem c]
#guard check (mem b :: join) [mem c]
#guard !check (mem c :: join) [mem a]
#guard check join [sub a c,sub b c]
#guard !check join [sub c b]

private def reversed := meet ++ (decl d owlIntersectionOf "3" :: ba)
private def extra := [decl d owlUnionOf "5",first "5" (.bnode "other"),next "5" "3"]
private def wider := join ++ extra ++ ba
#guard check (mem c :: reversed) [mem d,equiv c d]
#guard check (mem c :: wider) [mem d,sub c d]
#guard !check (mem d :: wider) [mem c]
#guard !check wider [equiv c d]
#guard check (decl d owlIntersectionOf "2" :: meet) [sub c d]
#guard !check (decl d owlIntersectionOf "2" :: meet) [sub d c]
#guard check (decl d owlIntersectionOf "5" :: first "5" b :: next "5" "1" :: meet)
  [equiv c d]

-- Missing or cyclic tails never supply the empty intersection.
private def start := [decl c owlIntersectionOf "1",first "1" a]
#guard !check start [sub c a]
#guard !check (next "1" "1" :: start) [sub c a]
#guard !check (next "1" "2" :: stop "2" :: start) [sub c a]
#guard check (stop "1" :: start) [sub c a]
#guard !check (⟨x,rdfType,.literal (Literal.string "v")⟩ :: join) [sub a c]
#guard !check join [⟨x,rdfType,.literal (Literal.string "v")⟩]

-- An empty intersection contains every resource. Conclusion IRIs
-- must still be available in the vocabulary of each interpretation.
private def full : Triple := ⟨c,owlIntersectionOf,.iri rdfNil⟩
#guard check [full,mem a] [mem c]
#guard !check [full] [mem c]
#guard !check [⟨c,owlUnionOf,.iri rdfNil⟩,mem a] [mem c]

theorem same_graph (xs ys : List Triple) :
    check (xs ++ xs.reverse) (ys.reverse ++ ys) = check xs ys :=
  check_congr (fun _ => by simp) (fun _ => by simp)

/-- The empty intersection class contains every resource, including
itself, for either choice of the tuple extension. -/
theorem empty_meet {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    Rdf2004.Entails D multiple (· = graph2004 [full] (by decide))
      (· = graph2004 [⟨c,rdfType,c.toTerm⟩] (by decide)) :=
  entails D multiple (xs := [full]) (ys := [⟨c,rdfType,c.toTerm⟩])
    (by decide +kernel) (by decide) (by decide)

#print axioms same_graph
#print axioms empty_meet
end L4Factoidal.OWL.RdfBased.BooleanCheck.Tests
