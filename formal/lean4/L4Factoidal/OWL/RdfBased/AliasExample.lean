/-
A concrete client of AliasModel using the substitute OWL datatype
meanings of Model.Toy. The old vocabulary consists of W3C names.
Extend the syntax parameter to include the absolute IRIs admitted
by the project's IRI recogniser. The code does not establish that
this recogniser implements the whole of RFC 3987.

The model has no rdf:first edges. An obligatory such edge in a
conclusion excludes all possible assignments of its blank nodes.
This is an example interpretation, not a general axiom about lists.
-/
import L4Factoidal.OWL.RdfBased.AliasModel
import L4Factoidal.OWL.RdfBased.Model.Example
import L4Factoidal.RDF.IriSyntax

namespace L4Factoidal.OWL.RdfBased.AliasExample
open L4Factoidal.RDF Spec2004 RL Model SharedRestrictionCheck
open AliasSearch (Plan)

def spec (r : Reading) := Toy.spec (fun u => Toy.absolute u ∨ isAbsoluteIri u.val = true) r

theorem base (r : Reading) (multiple : Bool) :
    Rdf2004.Interpretation (spec r) multiple (Toy.effective r)
      Toy.assignment (parameters multiple) Toy.realise := by
  have old := Toy.interpretation r multiple
  have valid : (Toy.effective r).Valid (spec r).syntaxRules := by
    refine ⟨fun u hu => ?_,old.syntaxValid.2.1,fun t ht => ?_⟩
    · have ok := old.syntaxValid.1 u hu
      exact ⟨ok.1,.inl ok.2⟩
    · have ok := old.syntaxValid.2.2 t ht
      exact ⟨ok.1,.inl ok.2⟩
  exact ⟨valid,old.names,old.rdf,old.coverage,old.values,old.unrecognised,old.mode,old.tables⟩

theorem fixes (r : Reading) (plan : Plan) : Rename.Fixes (spec r) plan.change := by
  have all : VocabularyTables.datatypeNames.all Rename.protectedName = true := by decide +kernel
  intro u d entry
  have hit := List.all_eq_true.mp all u (Toy.entry.mp entry).1
  exact Rename.fixed_target plan.change hit

theorem stable (multiple : Bool) (plan : Plan) : Rename.Stable (parameters multiple) plan.change :=
  fun _ _ _ _ h => False.elim h

def input (u : WfIri) : Bool :=
  isAbsoluteIri u.val && u.val.toList.all fun c =>
    decide (0x20 ≤ c.toNat ∧ (c.toNat < 0x7f ∨ 0x9f < c.toNat))

def names (t : Triple) : Bool :=
  input t.p && (match t.s with | .iri u => input u | .bnode _ => true) &&
    (match t.o with | .iri u => input u | .bnode _ => true | _ => false)

private theorem reference (r : Reading) (u : WfIri) (ok : input u = true) :
    (spec r).syntaxRules.Reference u := by
  simp only [input,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.2,.inr ok.1⟩

theorem valid (r : Reading) {xs : List Triple} (hx : resourceOnly xs = true)
    (ok : xs.all names = true) : (graph2004 xs hx).Valid (spec r).syntaxRules := by
  let v : Vocabulary := ⟨(spec r).syntaxRules.Reference,fun _ => False,fun _ => False⟩
  have hv : v.Valid (spec r).syntaxRules := ⟨fun _ h => h,fun _ h => h.elim,fun _ h => h.elim⟩
  apply hv.graph
  rintro ⟨s,q,o⟩ ⟨proj,mem⟩
  have hit := List.all_eq_true.mp ok _ mem
  simp only [names,Statement.project,Bool.and_eq_true] at hit
  obtain ⟨⟨pred,sub⟩,obj⟩ := hit
  refine ⟨?_,reference r _ pred,?_⟩
  · cases s with
    | iri => exact reference r _ sub
    | bnode => trivial
  · cases o with
    | iri => exact reference r _ obj
    | bnode => trivial
    | typed => contradiction
    | plain l => obtain ⟨_,_ | _⟩ := l <;> contradiction

def check (xs : List Triple) : Bool :=
  xs.all names && (AliasSearch.find xs).isSome

def counter (xs ys : List Triple) : Bool :=
  check xs && ys.all names && ys.any fun t => decide (t.p = rdfFirst)

theorem check_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,List.all_eq_true,same,AliasSearch.find_congr same]

theorem counter_congr {xs xs' ys ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (goal : ∀ t, t ∈ ys ↔ t ∈ ys') :
    counter xs ys = counter xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [counter,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,check_congr source,goal]

theorem consistent (r : Reading) (multiple : Bool) {xs : List Triple}
    (hx : resourceOnly xs = true) (ok : check xs = true) :
    Rdf2004.Consistent (spec r) multiple (· = graph2004 xs hx) := by
  obtain ⟨syntaxOk,found⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨plan,hit⟩ := Option.isSome_iff_exists.mp found
  exact AliasSearch.consistent (base r multiple) (fixes r plan) (stable multiple plan)
    hx (valid r hx syntaxOk) hit

theorem nonentailment (r : Reading) (multiple : Bool) {xs ys : List Triple}
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) (ok : counter xs ys = true) :
    ¬ Rdf2004.Entails (spec r) multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  simp only [counter,check,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨syntaxOk,found⟩,_⟩,t,mem,eq⟩ := ok
  obtain ⟨plan,hit⟩ := Option.isSome_iff_exists.mp found
  refine AliasSearch.countermodel (base r multiple) (fixes r plan) (stable multiple plan)
    hx (valid r hx syntaxOk) hit hy ⟨t,mem,?_⟩
  rw [eq]
  exact no_link

#print axioms base
#print axioms check_congr
#print axioms counter_congr
#print axioms consistent
#print axioms nonentailment
end L4Factoidal.OWL.RdfBased.AliasExample
