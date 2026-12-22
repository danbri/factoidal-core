/-
RDF Concepts (2004) §6.5, RDF Semantics (2004) §5.1, OWL 2
RDF-Based Semantics §4.2. The shared term representation can
identify a bare string with an explicitly typed xsd:string.

The assignment on the two RDF 2004 terms is constrained separately
by vocabulary coverage. For equal projections it suffices to check
lexical validity on the one ambiguous datatype.
-/
import L4Factoidal.OWL.RdfBased.JointReadable

namespace L4Factoidal.OWL.RdfBased.SharedLiteral
open L4Factoidal.RDF Spec2004

/-- A sufficient test for agreement of denotations. A non-string
requires no lexical check because its RDF 2004 preimage is unique. -/
def stable (w : WfLiteral) : Bool :=
  if w.val.datatype = xsdString then
    JointReadable.check ⟨w.val.lexicalForm,xsdString⟩
  else true

theorem string_cases {x : Object} {px : x.Projectable} {w : WfLiteral}
    (hx : x.project px = .literal w) (dt : w.val.datatype = xsdString) :
    x = .plain ⟨w.val.lexicalForm,none⟩ ∨ x = .typed ⟨w.val.lexicalForm,xsdString⟩ := by
  rcases x with _ | _ | ⟨s,_ | _⟩ | ⟨s,u⟩
  · contradiction
  · contradiction
  · cases hx
    exact .inl rfl
  · cases hx
    exact ((by decide : rdfLangString ≠ xsdString) dt).elim
  · cases hx
    change u = xsdString at dt
    subst u
    exact .inr rfl

theorem recover {x : Object} {px : x.Projectable} {w : WfLiteral}
    (hx : x.project px = .literal w) (dt : w.val.datatype ≠ xsdString) :
    Object.recover (.literal w) = some x := by
  rw [← hx,Object.recover_project]
  cases x with
  | typed t => cases hx; exact dt
  | _ => trivial

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {v : Vocabulary} {i : RDF.Interp} {l : Assignment i}
    {p : Parameters i} {embed : JointDatatypes.Domain o → i.idom}

theorem string_value
    (model : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
    {s : String} (plain : v.plain ⟨s,none⟩) (typed : v.typed ⟨s,xsdString⟩)
    (ok : JointReadable.check ⟨s,xsdString⟩ = true) :
    l.typed ⟨s,xsdString⟩ = l.plain ⟨s,none⟩ := by
  obtain ⟨d,x,entry,read⟩ := JointReadable.sound o iri tag r ok
  obtain ⟨k,hk,_,lex⟩ := (JointDatatypes.rdf o iri tag r).standard_entry xsdString (by decide)
  obtain rfl := Option.some.inj (hk.symm.trans entry)
  exact model.string_value plain typed ((lex s).symm.trans read)

/-- This applies to any two covered occurrences in one graph, even
when the projection identifies their triples. Neither RDF reading
needs to add an absent literal to the vocabulary for this result. -/
theorem equal
    (model : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
    (a : BnodeAssignment i.idom) {x y : Object} {px : x.Projectable} {py : y.Projectable}
    {w : WfLiteral} (cx : v.CoversObject x) (cy : v.CoversObject y)
    (hx : x.project px = .literal w) (hy : y.project py = .literal w)
    (ok : stable w = true) : l.object a x = l.object a y := by
  by_cases dt : w.val.datatype = xsdString
  · rw [stable,if_pos dt] at ok
    rcases string_cases hx dt with rfl | rfl <;> rcases string_cases hy dt with rfl | rfl
    · rfl
    · exact (string_value model cx cy ok).symm
    · exact string_value model cy cx ok
    · rfl
  · exact congrArg (l.object a) (Option.some.inj ((recover hx dt).symm.trans (recover hy dt)))

#print axioms string_cases
#print axioms recover
#print axioms string_value
#print axioms equal
end L4Factoidal.OWL.RdfBased.SharedLiteral
