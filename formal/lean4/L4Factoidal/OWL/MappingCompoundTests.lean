/-
OWL 2 Mapping §3.2.5. Concrete derivations of the Table 16 compound
patterns and Table 18 compatibility patterns. Each side graph is
given independently of the occurrence's main triple.
-/
import L4Factoidal.OWL.MappingCompoundAxioms

namespace L4Factoidal.OWL.Mapping.Axioms.CompoundTests
open L4Factoidal.RDF Struct

private def c : WfIri := ⟨"urn:class:C", rfl⟩
private def d : WfIri := ⟨"urn:class:D", rfl⟩
private def p : WfIri := ⟨"urn:op:p", rfl⟩
private def q : WfIri := ⟨"urn:op:q", rfl⟩
private def i : WfIri := ⟨"urn:data:i", rfl⟩
private def j : WfIri := ⟨"urn:data:j", rfl⟩
private def k : WfIri := ⟨"urn:individual:k", rfl⟩
private def a : Assignments where
  CE
    | .iri x => if x == c || x == d then some (.cls x) else none
    | _ => none
  OPE
    | .iri x => if x == p || x == q then some (.prop x) else none
    | .bnode x => if x == "inv" then some (.inverse q) else none
  DPE
    | .iri x => if x == i || x == j then some x else none
    | _ => none
  AP _ := none
  DR _ := none

private def edges (x : BNodeId) (y next : Term) : GraphDen :=
  {⟨.bnode x, rdfFirst, y⟩} ∪ {⟨.bnode x, rdfRest, next⟩}

private def pair (x y : Term) : GraphDen :=
  edges "u" x (.bnode "v") ∪ (edges "v" y (.iri rdfNil) ∪ ∅)

private theorem two (x y : Term) : Sequence (.bnode "u") [x, y] (pair x y) :=
  ⟨["u", "v"], .cons "u" x (.cons "v" y .nil (by decide)) (by change "u" ∉ ["v"]; decide)⟩

private def classSide := pair (.iri d) (.iri c)
private theorem classes : Assigned a.CE (.bnode "u") [.cls d, .cls c] classSide :=
  ⟨[.iri d, .iri c], two _ _, rfl⟩

private def ac := typeTriple (.bnode "n") owlAllDisjointClasses
private def ap := typeTriple (.bnode "n") owlAllDisjointProperties

theorem disjoint : Compound a ⟨ac, .disjointClasses [] [.cls d, .cls c]⟩
    ({⟨.bnode "n", owlMembers, .bnode "u"⟩} ∪ classSide) :=
  .disjointClasses "n" classes (by decide)

theorem disjoint_union : Compound a
    ⟨⟨.iri c, owlDisjointUnionOf, .bnode "u"⟩, .disjointUnion [] c [.cls d, .cls c]⟩ classSide :=
  .disjointUnion rfl classes (by decide)

private def objectSide := pair (.iri p) (.bnode "inv")
private theorem objects : Assigned a.OPE (.bnode "u") [.prop p, .inverse q] objectSide :=
  ⟨[.iri p, .bnode "inv"], two _ _, rfl⟩

theorem chain : Compound a ⟨⟨.iri q, owlPropertyChainAxiom, .bnode "u"⟩,
    .subObjectPropertyOf [] (.chain [.prop p, .inverse q]) (.prop q)⟩ objectSide :=
  .propertyChain rfl objects (by decide)

theorem disjoint_objects : Compound a ⟨ap, .disjointObjectProperties [] [.prop p, .inverse q]⟩
    ({⟨.bnode "n", owlMembers, .bnode "u"⟩} ∪ objectSide) :=
  .disjointObjectProperties "n" objects (by decide)

theorem disjoint_data : Compound a ⟨ap, .disjointDataProperties [] [j, i]⟩
    ({⟨.bnode "n", owlMembers, .bnode "u"⟩} ∪ pair (.iri j) (.iri i)) :=
  .disjointDataProperties "n" ⟨[.iri j, .iri i], two _ _, rfl⟩ (by decide)

-- Table 16 accepts interleaved keys even though the forward mapping
-- places the object properties first.
theorem mixed_key : Compound a ⟨⟨.iri c, owlHasKey, .bnode "u"⟩,
    .hasKey [] (.cls c) [.prop p] [j]⟩ (pair (.iri j) (.iri p)) :=
  .hasKey [.iri j, .iri p] rfl (two _ _) (.data rfl (.obj rfl .nil)) (.inr (by decide))

theorem key_partition :
    KeyPartition a [.iri i, .iri p, .iri j, .bnode "inv"] [.prop p, .inverse q] [i, j] :=
  .data rfl (.obj rfl (.data rfl (.obj rfl .nil)))

private def distinct : Occurrence :=
  ⟨typeTriple (.bnode "n") owlAllDifferent, .differentIndividuals [] [.anon "w", .named k]⟩

theorem both_spellings :
    Compound a distinct ({⟨.bnode "n", owlMembers, .bnode "u"⟩} ∪ pair (.bnode "w") (.iri k)) ∧
    Compound a distinct ({⟨.bnode "n", owlDistinctMembers, .bnode "u"⟩} ∪ pair (.bnode "w") (.iri k)) :=
  ⟨.differentIndividuals "n" [.bnode "w", .iri k] (.inl rfl) (two _ _) (by decide),
   .differentIndividuals "n" [.bnode "w", .iri k] (.inr rfl) (two _ _) (by decide)⟩

private def negative := typeTriple (.bnode "n") owlNegativePropertyAssertion

theorem negative_object : Compound a
    ⟨negative, .negativeObjectPropertyAssertion [] (.prop p) (.named k) (.anon "w")⟩
    ({⟨.bnode "n", owlSourceIndividual, .iri k⟩} ∪
     {⟨.bnode "n", owlAssertionProperty, .iri p⟩} ∪
     {⟨.bnode "n", owlTargetIndividual, .bnode "w"⟩}) :=
  .negativeObject "n" (.iri k) (.bnode "w") (y := .iri p) rfl

theorem negative_data : Compound a
    ⟨negative, .negativeDataPropertyAssertion [] i (.anon "w") (Literal.string "zero")⟩
    ({⟨.bnode "n", owlSourceIndividual, .bnode "w"⟩} ∪
     {⟨.bnode "n", owlAssertionProperty, .iri i⟩} ∪
     {⟨.bnode "n", owlTargetValue, .literal (Literal.string "zero")⟩}) :=
  .negativeData "n" (.bnode "w") _ (y := .iri i) rfl rfl

/-! ## Table 18 -/

private def equiv (pred : WfIri) (target : Term) (rhs : ClassExpr) : Occurrence :=
  ⟨⟨.iri c, pred, target⟩, .equivalentClasses [] [.cls c, rhs]⟩

theorem complement :
    Legacy a (equiv owlComplementOf (.iri d) (.complement (.cls d))) ∅ :=
  .complement (y := .iri d) rfl rfl

theorem empties :
    Legacy a (equiv owlUnionOf (.iri rdfNil) (.cls owlNothing)) ∅ ∧
    Legacy a (equiv owlIntersectionOf (.iri rdfNil) (.cls owlThing)) ∅ ∧
    Legacy a (equiv owlOneOf (.iri rdfNil) (.cls owlNothing)) ∅ :=
  ⟨.unionEmpty rfl, .intersectionEmpty rfl, .oneOfEmpty rfl⟩

private theorem single :
    Assigned a.CE (.bnode "u") [.cls d] (edges "u" (.iri d) (.iri rdfNil)) :=
  ⟨[.iri d], .singleton "u" (.iri d), rfl⟩

theorem singletons :
    Legacy a (equiv owlUnionOf (.bnode "u") (.cls d)) (edges "u" (.iri d) (.iri rdfNil)) ∧
    Legacy a (equiv owlIntersectionOf (.bnode "u") (.cls d)) (edges "u" (.iri d) (.iri rdfNil)) ∧
    Legacy a (equiv owlOneOf (.bnode "u") (.oneOf [.named k])) (edges "u" (.iri k) (.iri rdfNil)) :=
  ⟨.unionSingle rfl single, .intersectionSingle rfl single, .oneOf [k] rfl (.singleton _ _) (by decide)⟩

theorem many :
    Legacy a (equiv owlUnionOf (.bnode "u") (.union [.cls d, .cls c])) classSide ∧
    Legacy a (equiv owlIntersectionOf (.bnode "u") (.intersection [.cls d, .cls c])) classSide :=
  ⟨.union rfl classes (by decide), .intersection rfl classes (by decide)⟩

/-! ## Rejections -/

theorem no_empty_key (a : Assignments) (main : Triple) (x : ClassExpr) (g : GraphDen) :
    ¬ Compound a ⟨main, .hasKey [] x [] []⟩ g := by
  intro h
  cases h with
  | hasKey _ _ _ _ nonempty => simp at nonempty

theorem no_short_chain (a : Assignments) (main : Triple) (p q : ObjPropExpr) (g : GraphDen) :
    ¬ Compound a ⟨main, .subObjectPropertyOf [] (.chain [p]) q⟩ g := by
  intro h
  cases h with
  | propertyChain _ _ arity => simp at arity

theorem undefined_member (h : Term) (g : GraphDen) :
    ¬ Assigned (fun _ => none) h [ClassExpr.cls d] g := by
  rintro ⟨xs, _, values⟩
  cases xs <;> simp at values

theorem no_blank_legacy (a : Assignments) (p : WfIri) (t : Term) (ax : Axiom) (g : GraphDen) :
    ¬ Legacy a ⟨⟨.bnode "c", p, t⟩, ax⟩ g := by
  intro h
  cases h

-- Even a complete match cannot consume a third edge on the cell.
theorem no_extra :
    ¬ Sequence (.bnode "u") [.iri d]
      (edges "u" (.iri d) (.iri rdfNil) ∪ {⟨.bnode "u", rdfsLabel, .iri k⟩}) := by
  rintro ⟨cells, f⟩
  have len : cells.length = 1 := f.pattern.length
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
  have eq : "u" = x := Term.bnode.inj f.pattern.head_eq
  subst x
  have pattern : ListPattern (edges "u" (.iri d) (.iri rdfNil))
      (.bnode "u") ⟨["u"], [.iri d]⟩ :=
    .cons (tail := .empty) (next := .iri rdfNil) (.inl rfl) (.inr rfl) .nil (by decide)
  have extra : (⟨.bnode "u", rdfsLabel, .iri k⟩ : Triple) ∈ edges "u" (.iri d) (.iri rdfNil) :=
    f.least pattern (.inr rfl)
  rcases extra with h | h <;> exact absurd (congrArg Triple.p h) (by decide +kernel)

#print axioms chain
#print axioms mixed_key
#print axioms both_spellings
#print axioms negative_data
#print axioms empties
#print axioms singletons
#print axioms no_empty_key
#print axioms no_short_chain
#print axioms no_extra

end L4Factoidal.OWL.Mapping.Axioms.CompoundTests
