/-
An incomplete search for aliases in a resource-only RDF graph.
Every occurrence of an IRI uses one name map, including occurrences
as a predicate. Blank nodes share an assignment within the graph.

The search can discard candidates. A separate membership check
validates a returned assignment against the facts proved from the
OWL 2 RDF-Based Semantics tables. Failure gives no semantic verdict.
-/
import L4Factoidal.OWL.RdfBased.AliasFacts
import L4Factoidal.OWL.RdfBased.Rename
import L4Factoidal.OWL.RdfBased.ResourceOrder

namespace L4Factoidal.OWL.RdfBased.AliasSearch
open L4Factoidal.RDF RL SharedRestrictionCheck

structure Plan where
  names : WfIri → WfIri
  blanks : BNodeId → WfIri

def Plan.change (plan : Plan) : Rename.Change := ⟨plan.names,false⟩

def ground (plan : Plan) (t : Triple) : Triple :=
  let name := Rename.target plan.change
  let s := match t.s with
    | .iri u => Subject.iri (name u)
    | .bnode b => Subject.iri (plan.blanks b)
  let o := match t.o with
    | .iri u => Term.iri (name u)
    | .bnode b => Term.iri (plan.blanks b)
    | other => other
  ⟨s,name t.p,o⟩

def accepts (plan : Plan) (xs : List Triple) : Bool :=
  xs.all fun t => decide (ground plan t ∈ AliasFacts.facts)

theorem accepts_congr (plan : Plan) {xs ys : List Triple}
    (same : ∀ t, t ∈ xs ↔ t ∈ ys) : accepts plan xs = accepts plan ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,List.all_eq_true,same]

/-! ## Candidate generation -/

/-- The search retains at most this many partial assignments between
triples. There is no such limit in the interpretation conditions. -/
def maxCandidates : Nat := 32

/-- The two constructors of Subject keep blank labels separate from
IRIs even when their strings are identical. -/
private abbrev Bindings := List (Subject × WfIri)

private def bind (bs : Bindings) (entry : Subject × WfIri) : Option Bindings :=
  match bs.lookup entry.1 with
  | some old => if old = entry.2 then some bs else none
  | none => some (entry :: bs)

private def fresh (bs : Bindings) (s : Subject) (u : WfIri) : Option Bindings :=
  if u = owlThing ∨ u = owlSameAs ∨ u = owlBottomDataProperty then bind bs (s,u)
  else none

/-- A protected name must match literally. Fresh names and blank
nodes can denote any of three resources from the ground facts. -/
private def matchName (bs : Bindings) (s : Subject) (u : WfIri) : Option Bindings :=
  match s with
  | .iri x =>
    if Rename.keep x then if x = u then some bs else none
    else fresh bs s u
  | .bnode _ => fresh bs s u

/-- The bindings required for one triple to match one ground fact.
Repetition of a name within the triple imposes equality too. -/
private def requirements (t fact : Triple) : Option Bindings := do
  let .iri s := fact.s | none
  let .iri o := fact.o | none
  let obj ← t.o.toSubject?
  let bs ← matchName [] (.iri t.p) fact.p
  let bs ← matchName bs t.s s
  matchName bs obj o

private def extend : List Triple → List Bindings → List Bindings
  | [], candidates => candidates
  | _ :: _, [] => []
  | t :: ts, candidates =>
    let choices := AliasFacts.facts.filterMap (requirements t)
    let next := candidates.flatMap fun bs =>
      choices.filterMap fun extra => extra.foldlM bind bs
    extend ts (next.take maxCandidates)

private def complete (bs : Bindings) : Plan where
  names u := (bs.lookup (.iri u)).getD u
  blanks b := (bs.lookup (.bnode b)).getD owlThing

private def propose (xs : List Triple) : List Plan :=
  (extend (Legacy.ordered xs) [[]]).map complete

/-- Search a deterministic, duplicate-free presentation and verify
the candidate on the input. -/
def find (xs : List Triple) : Option Plan :=
  if resourceOnly xs then (propose xs).find? (fun plan => accepts plan xs)
  else none

theorem accepted {xs : List Triple} {plan : Plan} (h : find xs = some plan) :
    accepts plan xs = true := by
  unfold find at h
  split at h
  · have checked := List.find?_some h
    exact checked
  · contradiction

theorem resource {xs : List Triple} {plan : Plan} (h : find xs = some plan) :
    resourceOnly xs = true := by
  unfold find at h
  split at h
  · assumption
  · contradiction

theorem find_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    find xs = find ys := by
  unfold find
  rw [← Legacy.resource_congr same]
  split
  · have eq : (fun plan => accepts plan xs) = (fun plan => accepts plan ys) :=
      funext fun plan => accepts_congr plan same
    unfold propose
    rw [Legacy.ordered_congr same (by assumption),eq]
  · rfl

/-! ## Controls -/

private def x : WfIri := ⟨"urn:example:x",rfl⟩
private def r : WfIri := ⟨"urn:example:r",rfl⟩
private def edge : Triple := ⟨.iri x,r,.bnode "b"⟩
private def data : Triple := ⟨.iri r,rdfType,.iri owlDatatypeProperty⟩

#guard (find []).isSome
#guard (find [edge,⟨.iri r,rdfType,.iri owlSymmetricProperty⟩,edge]).isSome
#guard (find [data,⟨.bnode "urn:example:r",rdfType,.iri owlClass⟩]).isSome
-- Neither a name nor a blank can change its alias between two triples.
#guard (find [edge,data]).isNone
#guard (find [⟨.bnode "b",rdfType,.iri owlClass⟩,
  ⟨.bnode "b",rdfType,.iri owlDatatypeProperty⟩]).isNone
-- Protected names, literals and triple terms cannot pass as fresh names.
#guard (find [⟨.iri owlThing,rdfType,.iri owlDatatypeProperty⟩]).isNone
#guard (find [⟨.iri x,r,.literal (Literal.string "text")⟩]).isNone
#guard (find [⟨.iri x,r,.tripleTerm (.iri x) r (.bnode "b")⟩]).isNone

#print axioms accepted
#print axioms resource
#print axioms find_congr
end L4Factoidal.OWL.RdfBased.AliasSearch
