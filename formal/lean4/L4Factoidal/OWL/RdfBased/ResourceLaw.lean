/-
A small language for clients of OWL 2 RDF-Based Semantics.
A law must hold for every assignment of its variables to resources.
Proofs use the interpretation tables. The search procedure and
concrete graph representations are separate clients of these proofs.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.RdfBased.ResourceLaw
open L4Factoidal.RDF

inductive Symbol where
  | var (index : Nat)
  | iri (name : WfIri)

abbrev a := Symbol.var 0
abbrev b := Symbol.var 1
abbrev c := Symbol.var 2
abbrev d := Symbol.var 3
abbrev e := Symbol.var 4
abbrev f := Symbol.var 5
abbrev g := Symbol.var 6
abbrev k := Symbol.var 7

structure Atom where
  s : Symbol
  p : Symbol
  o : Symbol

def Symbol.value (i : RDF.Interp) (ρ : Nat → i.idom) : Symbol → i.idom
  | .var n => ρ n
  | .iri u => i.iIri u

def Atom.Holds (i : RDF.Interp) (ρ : Nat → i.idom) (t : Atom) : Prop :=
  i.iext (t.p.value i ρ) (t.s.value i ρ) (t.o.value i ρ)

def Implies (i : RDF.Interp) (ρ : Nat → i.idom) (conclusion : Prop) : List Atom → Prop
  | [] => conclusion
  | t :: ts => t.Holds i ρ → Implies i ρ conclusion ts

def Valid (body : List Atom) (head : Atom) : Prop :=
  ∀ {i : RDF.Interp} {p : Parameters i}, SemanticTables i p → ∀ ρ : Nat → i.idom,
    Implies i ρ (head.Holds i ρ) body

structure Law where
  body : List Atom
  head : Atom
  sound : Valid body head

end L4Factoidal.OWL.RdfBased.ResourceLaw
