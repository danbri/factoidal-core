/-
OWL 2 Mapping to RDF Graphs (2012), §§3.2.1–3.2.4,
Tables 3, 5–6, 9, 13 and 15.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

A list can repeat a member without repeating a cell. When these
patterns force two occurrences of the same expression, later checks
of structural arity must take account of structural identity.
-/
import L4Factoidal.OWL.MappingSpec

namespace L4Factoidal.OWL.Mapping.RepeatedIntersection
open L4Factoidal.RDF Struct

/-- Only the indicated predicates are allowed on the expression node.
The two list cells may carry other triples. -/
structure Shape (g : GraphDen) (b head tail : BNodeId) (x : Subject) : Prop where
  edge : (⟨.bnode b,owlIntersectionOf,.bnode head⟩ : Triple) ∈ g
  only : ∀ p o, (⟨.bnode b,p,o⟩ : Triple) ∈ g →
    (p = rdfType ∧ o = .iri owlClass) ∨ (p = owlIntersectionOf ∧ o = .bnode head)
  exactList : ExactList g (.bnode head) ⟨[head,tail],[x.toTerm,x.toTerm]⟩

variable {g : GraphDen} {b head tail : BNodeId} {x : Subject} {c : ClassExpr}

/-- List criterion.
Says: four functional slots on two distinct cells suffice for this list.
Does not say: a general RDF collection has functional first and rest. -/
theorem exact_of_edges (fresh : head ≠ tail)
    (first : (⟨.bnode head,rdfFirst,x.toTerm⟩ : Triple) ∈ g)
    (rest : (⟨.bnode head,rdfRest,.bnode tail⟩ : Triple) ∈ g)
    (second : (⟨.bnode tail,rdfFirst,x.toTerm⟩ : Triple) ∈ g)
    (last : (⟨.bnode tail,rdfRest,.iri rdfNil⟩ : Triple) ∈ g)
    (a : FunctionalAt g head rdfFirst) (b : FunctionalAt g head rdfRest)
    (c : FunctionalAt g tail rdfFirst) (d : FunctionalAt g tail rdfRest) :
    ExactList g (.bnode head) ⟨[head,tail],[x.toTerm,x.toTerm]⟩ := by
  refine ⟨.cons first rest (.cons second last .nil (by simp [Collection.empty]))
    (by simp [Collection.cons,Collection.empty,fresh]),?_⟩
  intro cell mem
  change cell ∈ [head,tail] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨a,b⟩
  · exact ⟨c,d⟩

/-- Preservation.
Says: a Table 6 output with a blank subject was already present.
Does not say: named subjects are unaffected by that table. -/
theorem table6_blank {p : WfIri} {o : Term}
    (hit : (⟨.bnode b,p,o⟩ : Triple) ∈ table6 g) :
    (⟨.bnode b,p,o⟩ : Triple) ∈ g := by
  obtain ⟨t,mem,⟨_,eq⟩ | ⟨op,eq⟩ | ⟨oc,eq⟩⟩ := hit
  · exact eq.symm ▸ mem
  · have same : Subject.bnode b = t.s := congrArg Triple.s eq
    have named := op.1.1
    rw [← same] at named
    exact named.elim
  · have same : Subject.bnode b = t.s := congrArg Triple.s eq
    have named := oc.1.1
    rw [← same] at named
    exact named.elim

#print axioms exact_of_edges
#print axioms table6_blank

/-- Origin of a binding.
Says: each new blank-node CE binding comes from a class production
whose entire pattern is included in the initial graph of this run.
Does not say: a completed run binds all blank nodes. -/
theorem origin {a z : Assignments} {r : GraphDen} (run : Expressions.Run a g z r)
    (ce : z.CE (.bnode b) = some c) :
    a.CE (.bnode b) = some c ∨ ∃ mid u, ClassRule mid b c u ∧ u ⊆ g := by
  induction run with
  | done => exact .inl ce
  | @step a next z graph footprint rest _ rule sub _ _ ih =>
    rcases ih ce with here | ⟨mid,u,row,inside⟩
    · cases rule with
      | inverse | data => exact .inl here
      | @cls j e _ row =>
        by_cases same : b = j
        · subst j
          have eq : e = c := by simpa [Expressions.put] using here
          subst e
          exact .inr ⟨_,_,row,sub⟩
        · exact .inl (by simpa [Expressions.put,same] using here)
    · exact .inr ⟨mid,u,row,fun _ h => (inside h).1⟩

/-- Reverse mapping.
Says: the initial assignments introduce no blank-node CE bindings,
and the only graph enlargement relevant to this bound is Table 6.
Does not say: Table 6 alone is sufficient for a mapping. -/
theorem blank_rule {d : Declarations} (der : Derivation g d)
    (ce : der.maps.CE (.bnode b) = some c) :
    ∃ mid u, ClassRule mid b c u ∧ u ⊆ table6 g := by
  rcases origin der.expressions ce with first | ⟨mid,u,row,inside⟩
  · contradiction
  refine ⟨mid,u,row,?_⟩
  intro t hit
  obtain ⟨s,source,replacement⟩ := der.prepared.subset (inside hit)
  exact ⟨s,source.1.1,replacement⟩

private theorem original {u : GraphDen} {h : Term} {w : Collection}
    (pat : ListPattern u h w) (sub : u ⊆ table6 g) : ListPattern g h w := by
  induction pat with
  | nil => exact .nil
  | cons f r _ fresh ih =>
    exact .cons (table6_blank (sub f)) (table6_blank (sub r)) ih fresh

private theorem pair {α β : Type} {ys : List α} {v : β} {f : α → β}
    (inj : ∀ a b, f a = f b → a = b) (eq : ys.map f = [v,v]) : ∃ y, ys = [y,y] := by
  rcases ys with _ | ⟨y,_ | ⟨z,zs⟩⟩ <;> simp at eq
  have same := inj y z (eq.1.trans eq.2.1.symm)
  exact ⟨y,by rw [same,eq.2.2]⟩

private theorem identical {a : Assignments} {ys : List Subject} {cs : List ClassExpr}
    (members : ys.map Subject.toTerm = [x.toTerm,x.toTerm]) (assigned : Assigned a.CE ys cs) :
    ∃ y, cs = [y,y] := by
  obtain ⟨z,rfl⟩ := pair (by intro a b h; cases a <;> cases b <;> cases h <;> rfl) members
  exact pair (v := a.CE z) (f := some) (fun _ _ => Option.some.inj) assigned.symm

#print axioms origin
#print axioms blank_rule

private theorem Shape.members (s : Shape g b head tail x)
    {h : Term} {ys : List Term} {u : GraphDen} (seq : Sequence h ys u)
    (sub : classEdges b owlIntersectionOf h ∪ u ⊆ table6 g) :
    ys = [x.toTerm,x.toTerm] := by
  have edge : (⟨.bnode b,owlIntersectionOf,h⟩ : Triple) ∈ g :=
    table6_blank (sub (.inl (.inr rfl)))
  have eq := (s.only _ _ edge).resolve_left
    (fun h => (by decide : owlIntersectionOf ≠ rdfType) h.1)
  obtain ⟨cells,f⟩ := seq
  have path := original f.pattern (g := g) (fun _ hit => sub (.inr hit))
  rw [eq.2] at path
  exact congrArg Collection.members (s.exactList.unique path).symm

/-- Shape of a class expression.
Says: every candidate class production for this node uses a two-member
intersection, with the same assigned expression at both positions.
Does not say: there is any such candidate. -/
theorem Shape.rule (s : Shape g b head tail x) {a : Assignments} {u : GraphDen}
    (row : ClassRule a b c u) (sub : u ⊆ table6 g) :
    ∃ y, c = .intersection [y,y] := by
  have noRestriction : typeTriple (.bnode b) owlRestriction ∉ table6 g := by
    intro t
    rcases s.only _ _ (table6_blank t) with h | h
    · exact (by decide : Term.iri owlRestriction ≠ .iri owlClass) h.2
    · exact (by decide : rdfType ≠ owlIntersectionOf) h.1
  have noOther (p : WfIri) (nt : p ≠ rdfType) (ni : p ≠ owlIntersectionOf)
      {o : Term} (hit : (⟨.bnode b,p,o⟩ : Triple) ∈ table6 g) : False :=
    (s.only _ _ (table6_blank hit)).elim (fun h => nt h.1) (fun h => ni h.1)
  cases row with
  | intersection seq _ ce =>
    obtain ⟨y,rfl⟩ := identical (s.members seq sub) ce
    exact ⟨y,rfl⟩
  | intersectionSingle seq _ =>
    have impossible := s.members seq sub
    simp at impossible
  | intersectionNil seq => cases s.members seq sub
  | complement =>
    exact (noOther owlComplementOf (by decide) (by decide) (sub (.inr rfl))).elim
  | union | unionNil | unionSingle =>
    exact (noOther owlUnionOf (by decide) (by decide) (sub (.inl (.inr rfl)))).elim
  | oneOf | oneOfNil =>
    exact (noOther owlOneOf (by decide) (by decide) (sub (.inl (.inr rfl)))).elim
  | _ =>
    exfalso
    first
    | exact noRestriction (sub (.inl rfl))
    | exact noRestriction (sub (.inl (.inl rfl)))

/-- Consequence for all derivations.
Says: whenever this blank node is used as a class expression, its
assigned syntax has identical operands in the two list positions.
Does not say: the graph satisfies the structural multiplicity checks,
or that the class expression can be replaced by its single operand. -/
theorem Shape.forced (s : Shape g b head tail x) {d : Declarations}
    (der : Derivation g d) (ce : der.maps.CE (.bnode b) = some c) :
    ∃ y, c = .intersection [y,y] := by
  obtain ⟨mid,u,row,sub⟩ := blank_rule der ce
  exact s.rule row sub

#print axioms Shape.rule
#print axioms Shape.forced
end L4Factoidal.OWL.Mapping.RepeatedIntersection
