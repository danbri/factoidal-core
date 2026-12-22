/-
Controls for the optional RDFS-preserving preprocessing step.
-/
import L4Factoidal.OWL.RedundantListTypesCheck
import L4Factoidal.OWL.MappingChecked

namespace L4Factoidal.OWL.RedundantListTypesTests
open L4Factoidal.RDF Mapping RedundantListTypesCheck

private def typed (x : String) := typeTriple (.bnode x) rdfList
private def first (x : String) (o : Term) : Triple := ⟨.bnode x,rdfFirst,o⟩
private def rest (x : String) (o : Term) : Triple := ⟨.bnode x,rdfRest,o⟩
private def integer (s : String) : WfLiteral := ⟨⟨s,xsdInteger,none,none⟩,rfl⟩
private def f := first "x" (.literal (integer "1"))
private def r := rest "x" (.iri rdfNil)
private def t := typed "x"

#guard clean [t,f,r] == [f,r]
#guard clean [f,t,t,r,f] == [f,r,f]
#guard clean [r,f,t] == [r,f]
#guard clean [r,t] == [r,t]
#guard clean [f,t] == [f,t]
#guard clean [t,f,rest "y" (.iri rdfNil)] == [t,f,rest "y" (.iri rdfNil)]
#guard clean [t,first "x" (.iri rdfNil),r] == [t,first "x" (.iri rdfNil),r]
#guard clean [t,f,rest "x" (.literal (integer "0"))] == [t,f,rest "x" (.literal (integer "0"))]
#guard clean [t,f,r,typeTriple (.bnode "x") owlClass] == [f,r,typeTriple (.bnode "x") owlClass]
#guard clean [t,f,rest "x" (.iri rdfFirst)] == [f,rest "x" (.iri rdfFirst)]
#guard clean [t,f,rest "x" (.bnode "x")] == [f,rest "x" (.bnode "x")]

-- The two domains are genuine semantic hypotheses. A simple
-- interpretation can make every type assertion false.
private def simple : RDF.Interp where
  idom := Bool
  idomWit := false
  iIri p := p == rdfType
  iLit _ := false
  iTt _ _ _ := false
  iext p _ _ := p = false

theorem not_simple : ¬ GraphDen.SimpleEntailsMt (.ofList (clean [t,f,r])) (.ofList [t,f,r]) := by
  intro ent
  have h : GraphDen.Satisfies simple (.ofList (clean [t,f,r])) := by
    rw [show clean [t,f,r] = [f,r] by decide +kernel]
    refine ⟨fun _ => false,?_⟩
    intro u hu
    simp only [GraphDen.mem_ofList,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl <;> exact (by change (_ == rdfType) = false; decide)
  obtain ⟨a,ha⟩ := ent simple h
  have bad := ha t (List.mem_cons_self ..)
  change (rdfType == rdfType) = false at bad
  simp at bad

-- Two independent OWL 1 literal enumerations sharing the value 4.
-- The minimum is written using xsd:int. A strict result is requested
-- only after the explicit graph transformation.
private def p : WfIri := ⟨"urn:p",rfl⟩
private def i : WfIri := ⟨"urn:i",rfl⟩
private def one : WfLiteral :=
  ⟨⟨"1",⟨"http://www.w3.org/2001/XMLSchema#int",rfl⟩,none,none⟩,rfl⟩
private def cell (x s : String) (tail : Term) : List Triple :=
  [typed x, first x (.literal (integer s)), rest x tail]

private def data : List Triple :=
  [typeTriple (.bnode "ont") owlOntology, typeTriple (.iri p) owlDatatypeProperty,
   ⟨.iri p,rdfsRange,.bnode "left"⟩,typeTriple (.bnode "left") owlDataRange,
   ⟨.bnode "left",owlOneOf,.bnode "a"⟩,⟨.iri p,rdfsRange,.bnode "right"⟩,
   typeTriple (.bnode "right") owlDataRange,⟨.bnode "right",owlOneOf,.bnode "e"⟩,
   typeTriple (.iri i) owlThing,⟨.iri i,rdfType,.bnode "r"⟩,typeTriple (.bnode "r") owlRestriction,
   ⟨.bnode "r",owlOnProperty,.iri p⟩,⟨.bnode "r",owlMinCardinality,.literal one⟩] ++
  cell "a" "1" (.bnode "b") ++ cell "b" "2" (.bnode "c") ++
  cell "c" "3" (.bnode "d") ++ cell "d" "4" (.iri rdfNil) ++
  cell "e" "4" (.bnode "f") ++ cell "f" "5" (.bnode "g") ++ cell "g" "6" (.iri rdfNil)

private def hasRange (values : List String) : Struct.Axiom → Bool
  | .dataPropertyRange [] q (.oneOf ls) => p == q && ls == values.map integer
  | _ => false

private def readsBoth (xs : List Triple) : Bool :=
  match Checked.read xs with
  | none => false
  | some o => o.axioms.length == 5 &&
    o.axioms.any (hasRange ["1","2","3","4"]) && o.axioms.any (hasRange ["4","5","6"]) &&
    o.axioms.any fun a => match a with
      | .classAssertion [] (.dataMinCard 1 q none) (.named j) => p == q && i == j
      | _ => false

#guard (Checked.read data).isNone
#guard (clean data).length + 7 == data.length
#guard readsBoth (clean data)
#guard readsBoth (clean (data.reverse ++ data))
#guard (Checked.read (clean (rest "d" (.bnode "e") :: data))).isNone

#print axioms not_simple

end L4Factoidal.OWL.RedundantListTypesTests
