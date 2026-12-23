import L4Factoidal.OWL.ArityCheck

/-! Written trees exercise the arity checks independently of parsing,
entity typing, datatype lexical validity and semantic satisfiability. -/
namespace L4Factoidal.OWL.ArityCheck.Tests
open Struct Struct.Structural L4Factoidal.RDF

private def p : WfIri := ⟨"urn:test:p", rfl⟩
private def q : WfIri := ⟨"urn:test:q", rfl⟩
private def a : ClassExpr := .cls p
private def b : ClassExpr := .cls q
private def r : DataRange := .datatype p
private def s : DataRange := .datatype q

-- The two permutations below each satisfy the inner lower bound
-- but contribute only one identity to their parent.
private def u : ClassExpr := .union [a, b]
private def v : ClassExpr := .union [b, a, b]
private def x : DataRange := .intersection [r, s]
private def y : DataRange := .intersection [s, r, s]

#guard expr u && expr v && !expr (.intersection [u, v])
#guard !valid (.disjointClasses [] [u, v])
#guard !valid (.disjointUnion [] q [u, v])
#guard valid (.equivalentClasses [] [u, v, a])
#guard !expr (.minCard 2 (.inverse p) (some (.union [a, a])))
#guard !expr (.someValuesFrom (.prop p) (.oneOf []))
#guard expr (.oneOf [.anon "x", .anon "x"])

#guard range x && range y && !range (.union [x, y])
#guard !valid (.datatypeDefinition [] p (.complement (.union [x, y])))
#guard range (.union [x, r, y])
#guard !range (.oneOf [])
#guard range (.oneOf [Literal.string "x"])
#guard !range (.restriction p [])
#guard range (.restriction p [(q, Literal.string "x")])
#guard !expr (.dataExactCard 1 p (some (.oneOf [])))
#guard expr (.dataMaxCard 1 p none)

-- Data property coordinates count positions. The arity of an OWL 2
-- data range is one even if the same coordinate is written twice.
#guard !expr (.dataSomeValuesFrom [p, p] r)
#guard !expr (.dataAllValuesFrom [] r)
#guard expr (.dataSomeValuesFrom [p] x)
#guard !expr (.dataSomeValuesFrom [p] (.intersection [x, y]))
#guard !valid (.hasKey [] a [] [])
#guard valid (.hasKey [] a [] [p])
#guard valid (.hasKey [] a [.prop p] [])

#guard !valid (.equivalentDataProperties [] [p, p])
#guard valid (.disjointDataProperties [] [p, p, q])
#guard !valid (.equivalentObjectProperties [] [.prop p, .prop p])
#guard valid (.disjointObjectProperties [] [.prop p, .inverse p])
#guard !valid (.sameIndividual [] [.anon "x", .anon "x"])
#guard valid (.differentIndividuals [] [.named p, .anon p.val])

private def single := Axiom.subObjectPropertyOf [] (.single (.prop p)) (.prop q)
private def chain (ps : List ObjPropExpr) := Axiom.subObjectPropertyOf [] (.chain ps) (.prop q)

/-- A malformed explicit chain has the same structural sequence as
the single-property production. Its syntax still has to be checked. -/
theorem chain_forms : axiomId single = axiomId (chain [.prop p]) ∧
    valid single = true ∧ valid (chain []) = false ∧ valid (chain [.prop p]) = false ∧
    valid (chain [.prop p, .prop p]) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

#guard check {}
#guard check { axioms := [single, single, chain [.prop p, .prop p]] }
#guard !check { axioms := [single, chain [.prop p], single] }
#guard !check { axioms := [.subClassOf [] a (.allValuesFrom (.prop p) (.union [u, v]))] }

/-- Equal membership of written axioms suffices even on malformed input. -/
theorem presentation (o : Ontology) :
    check { o with axioms := o.axioms.reverse ++ o.axioms } = check o := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff, check_iff]
  simp [Arity.ontology, Ontology.written]

#print axioms chain_forms
#print axioms presentation
end L4Factoidal.OWL.ArityCheck.Tests
