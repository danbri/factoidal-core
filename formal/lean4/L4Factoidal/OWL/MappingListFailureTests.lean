/-
Controls for the Table 3 impossibility check. The RDF namespace IRI
and rdf:nil are different RDF terms irrespective of any interpretation.
-/
import L4Factoidal.OWL.MappingListFailureCheck

namespace L4Factoidal.OWL.Mapping.ListFailureTests
open L4Factoidal.RDF ListFailure

private def rdfNamespace : WfIri := ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#", rfl⟩
private def rational : WfIri := ⟨"http://www.w3.org/2002/07/owl#rational", rfl⟩
private def head : Term := .bnode "x"
private def next : Term := .bnode "y"
private def useList : Triple := ⟨.bnode "d", owlOneOf, head⟩
private def first (x : String) (v : Term) : Triple := ⟨.bnode x,rdfFirst,v⟩
private def rest (x : String) (v : Term) : Triple := ⟨.bnode x,rdfRest,v⟩
private def nil : Term := .iri rdfNil

private def enumeration (decimal fraction : String) (last : Term) : List Triple :=
  [useList, first "x" (.literal ⟨⟨decimal,xsdDecimal,none,none⟩,rfl⟩), rest "x" next,
   first "y" (.literal ⟨⟨fraction,rational,none,none⟩,rfl⟩), rest "y" last]

private def half := enumeration "0.5" "1/2" (.iri rdfNamespace)
private def third := enumeration "0.3333333333333333" "1/3" (.iri rdfNamespace)

#guard check half head
#guard check third head
#guard checkAny half
#guard checkAny third
#guard !checkAny (enumeration "0.5" "1/2" nil)
#guard !checkAny (enumeration "0.3333333333333333" "1/3" nil)

-- The bad terminator also prevents a match after removing any
-- selection of triples. The statement quantifies over all members.
theorem no_half {g : GraphDen} (sub : g ⊆ GraphDen.ofList half) (ys : List Term) :
    ¬ Sequence head ys g :=
  sound (xs := half) (head := head) (by decide +kernel) sub ys

theorem no_third {g : GraphDen} (sub : g ⊆ GraphDen.ofList third) (ys : List Term) :
    ¬ Sequence head ys g :=
  sound (xs := third) (head := head) (by decide +kernel) sub ys

example (g : GraphDen) : NoSequence g (.iri rdfNamespace) :=
  (iri_iff _).mpr (by decide)

-- Additional edges can enable a match. A successful pattern may
-- coexist with a failed check of uniqueness or slot closure.
private def branch := rest "y" nil :: half
#guard !check branch head
#guard !checkAny branch
#guard !ListCheck.checkGraph branch
#guard !check (first "x" nil :: branch) head

private def cycle := [useList, first "x" nil, rest "x" next, first "y" nil, rest "y" head]
#guard checkAny cycle
#guard check cycle next
#guard !check (rest "x" nil :: cycle) next
#guard !checkAny (rest "y" nil :: cycle)
#guard !checkAny [useList,first "x" nil,rest "x" head,rest "x" nil]
#guard !checkAny [first "x" nil, rest "x" head] -- no requested heads
#guard check [rest "x" nil] head
#guard check [first "x" nil] head
#guard !check [] nil
#guard check [] (.literal (Literal.string ""))
#guard check [⟨.iri rdfNamespace, rdfFirst, nil⟩, ⟨.iri rdfNamespace, rdfRest, nil⟩]
  (.iri rdfNamespace)
#guard !checkAny [useList, first "x" nil, rest "x" next, first "y" nil, rest "y" nil]
#guard checkAny (⟨.bnode "other", owlHasKey, .bnode "missing"⟩ :: branch)

example (xs : List Triple) (t : Triple) (h : Term) :
    check (t :: t :: xs.reverse) h = check (t :: xs) h :=
  check_congr (by apply GraphDen.ext; intro; simp) h

#print axioms no_half
#print axioms no_third

end L4Factoidal.OWL.Mapping.ListFailureTests
