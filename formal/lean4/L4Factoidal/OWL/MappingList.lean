/-
OWL 2 Mapping to RDF Graphs, second edition, §3, Table 3.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

This is a condition on the list patterns selected by OWL mapping
rules. It is not a well-formedness condition for RDF graphs. The
surrounding rule supplies the main node and constrains the members.
The graph is a set. The sequence of members is ordered and can repeat.
-/
import L4Factoidal.OWL.MappingVocabulary

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF

/-- A witness for the bindings of _:x₁ ... _:xₙ and y₁ ... yₙ.
The common terminator rdf:nil is not a list variable. -/
structure Collection where
  cells : List BNodeId
  members : List Term
  deriving DecidableEq, Repr

def Collection.empty : Collection := ⟨[], []⟩

def Collection.cons (x : BNodeId) (y : Term) (tail : Collection) : Collection :=
  ⟨x :: tail.cells, y :: tail.members⟩

/-- T(SEQ ...) with a specified main node. Matching must reach rdf:nil.
There is no truncation at a nonempty prefix and no internal cycle.
Singletons are the cons rule followed immediately by nil. -/
inductive ListPattern (g : GraphDen) : Term → Collection → Prop where
  | nil : ListPattern g (.iri rdfNil) .empty
  | cons {x : BNodeId} {y next : Term} {tail : Collection}
      (first : ⟨.bnode x, rdfFirst, y⟩ ∈ g)
      (rest : ⟨.bnode x, rdfRest, next⟩ ∈ g)
      (more : ListPattern g next tail) (fresh : x ∉ tail.cells) :
      ListPattern g (.bnode x) (.cons x y tail)

variable {g : GraphDen} {h k : Term} {a b : Collection}

theorem ListPattern.length (p : ListPattern g h a) :
    a.cells.length = a.members.length := by
  induction p with
  | nil => rfl
  | cons _ _ _ _ ih => exact congrArg Nat.succ ih

theorem ListPattern.distinct (p : ListPattern g h a) : a.cells.Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons _ _ _ fresh ih => exact List.nodup_cons.mpr ⟨fresh, ih⟩

/-- The order of the two sequences relates each member to its own
first edge, including every occurrence of a repeated value. -/
theorem ListPattern.at_position (p : ListPattern g h a) {i : Nat}
    (hi : i < a.cells.length) :
    ⟨.bnode a.cells[i], rdfFirst, a.members[i]'(p.length ▸ hi)⟩ ∈ g := by
  induction p generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons first _ _ _ ih =>
    cases i with
    | zero => exact first
    | succ n => exact ih (Nat.lt_of_succ_lt_succ hi)

/-- No cell in one match can be bound to a variable of a different
match. Quantifying over ordered pairs checks both directions. The
same non-cell member may occur in several sequences. -/
def Collection.Apart (a b : Collection) : Prop :=
  ∀ x ∈ a.cells, x ∉ b.cells ∧ Term.bnode x ∉ b.members

/-- `heads` denotes the full set of requested main nodes in the current
parsing step. Interior suffixes are not separate matches unless requested.
All complete matches are compared, including alternative bindings at a
single head. Duplicate occurrences of one binding count only once. -/
structure ListFamily (g : GraphDen) (heads : Term → Prop) : Prop where
  total : ∀ h, heads h → ∃ a, ListPattern g h a
  separate : ∀ h k a b, heads h → heads k → ListPattern g h a → ListPattern g k b →
    (h = k ∧ a = b) ∨ a.Apart b

theorem ListFamily.no_shared_tail {heads : Term → Prop} (ok : ListFamily g heads)
    (hh : heads h) (hk : heads k) (pa : ListPattern g h a) (pb : ListPattern g k b)
    {x : BNodeId} (ha : x ∈ a.cells) (hb : x ∈ b.cells) : h = k ∧ a = b :=
  (ok.separate h k a b hh hk pa pb).resolve_right fun d => (d x ha).1 hb

theorem ListFamily.unique {heads : Term → Prop} (ok : ListFamily g heads)
    (hh : heads h) (pa : ListPattern g h a) (pb : ListPattern g h b) : a = b := by
  cases pa with
  | nil => cases pb; rfl
  | cons f r more fresh =>
    cases pb with
    | cons f' r' more' fresh' =>
      exact (ok.no_shared_tail hh hh (.cons f r more fresh) (.cons f' r' more' fresh')
        (List.mem_cons_self ..) (List.mem_cons_self ..)).2

/-! ## Closure of the first and rest positions

The mapping must consume all triples of the input by the end of §3.
A complete match alone does not account for a second rdf:rest edge
leading to a dead end. The following separate requirement rules out
unused alternative edges at the selected cells. It does not test other
predicates or require unrelated list-shaped data to be used.
-/

def FunctionalAt (g : GraphDen) (x : BNodeId) (p : WfIri) : Prop :=
  ∀ u v, ⟨.bnode x, p, u⟩ ∈ g → ⟨.bnode x, p, v⟩ ∈ g → u = v

def Collection.Closed (a : Collection) (g : GraphDen) : Prop :=
  ∀ x ∈ a.cells, FunctionalAt g x rdfFirst ∧ FunctionalAt g x rdfRest

def ClosedSlots (g : GraphDen) (heads : Term → Prop) : Prop :=
  ∀ h a, heads h → ListPattern g h a → a.Closed g

def ExactList (g : GraphDen) (h : Term) (a : Collection) : Prop :=
  ListPattern g h a ∧ a.Closed g

theorem ExactList.unique (p : ExactList g h a) (q : ListPattern g h b) : a = b := by
  obtain ⟨p, closed⟩ := p
  induction p generalizing b with
  | nil => cases q; rfl
  | cons f r more _ ih =>
    cases q with
    | cons f' r' more' _ =>
      obtain ⟨ff, rr⟩ := closed _ (List.mem_cons_self ..)
      cases ff _ _ f f'
      cases rr _ _ r r'
      have eq := ih more' (fun x hx => closed x (List.mem_cons_of_mem _ hx))
      cases eq
      rfl

theorem ExactList.mem_iff (p : ExactList g h a) (y : Term) :
    y ∈ a.members ↔ ∃ x ∈ a.cells, (⟨.bnode x, rdfFirst, y⟩ : Triple) ∈ g := by
  constructor
  · intro hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    have hi' : i < a.cells.length := p.1.length.symm ▸ hi
    exact ⟨a.cells[i], List.getElem_mem hi', p.1.at_position hi'⟩
  · rintro ⟨x, hx, edge⟩
    have fx := (p.2 x hx).1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [fx _ _ edge (p.1.at_position hi)]
    exact List.getElem_mem _

/-! ## List occurrences in a mapping input

The object of each predicate below is a T(SEQ ...) main node in Tables
12–16 or 18. This selects the list positions. Each containing pattern
still needs to check the subject, operand sorts and arity of its axiom
or expression. Reification does not introduce a second list use via
owl:annotatedTarget.
-/

def owlIntersectionOf : WfIri := ⟨"http://www.w3.org/2002/07/owl#intersectionOf", rfl⟩
def owlUnionOf : WfIri := ⟨"http://www.w3.org/2002/07/owl#unionOf", rfl⟩
def owlOneOf : WfIri := ⟨"http://www.w3.org/2002/07/owl#oneOf", rfl⟩
def owlWithRestrictions : WfIri := ⟨"http://www.w3.org/2002/07/owl#withRestrictions", rfl⟩
def owlOnProperties : WfIri := ⟨"http://www.w3.org/2002/07/owl#onProperties", rfl⟩
def owlMembers : WfIri := ⟨"http://www.w3.org/2002/07/owl#members", rfl⟩
def owlDistinctMembers : WfIri := ⟨"http://www.w3.org/2002/07/owl#distinctMembers", rfl⟩
def owlDisjointUnionOf : WfIri := ⟨"http://www.w3.org/2002/07/owl#disjointUnionOf", rfl⟩
def owlPropertyChainAxiom : WfIri := ⟨"http://www.w3.org/2002/07/owl#propertyChainAxiom", rfl⟩
def owlHasKey : WfIri := ⟨"http://www.w3.org/2002/07/owl#hasKey", rfl⟩

def ListPredicate (p : WfIri) : Prop :=
  p = owlIntersectionOf ∨ p = owlUnionOf ∨ p = owlOneOf ∨
  p = owlWithRestrictions ∨ p = owlOnProperties ∨ p = owlMembers ∨
  p = owlDistinctMembers ∨ p = owlDisjointUnionOf ∨
  p = owlPropertyChainAxiom ∨ p = owlHasKey

def ListHead (g : GraphDen) (h : Term) : Prop :=
  ∃ t ∈ g, ListPredicate t.p ∧ t.o = h

/-- §3 prohibits alternative or intersecting bindings across possible
list matches. This is conditional on an actual match. An IRI occurring
in the predicate position alone does not establish that its object
must be read as a list before the vocabulary checks. -/
def SeparateLists (g : GraphDen) : Prop :=
  ∀ h k a b, ListHead g h → ListHead g k → ListPattern g h a → ListPattern g k b →
    (h = k ∧ a = b) ∨ a.Apart b

/-- Two different main triples cannot consume the same nonempty list.
The empty sequence consumes no list triples and binds no blank node. -/
def UniqueHeadUse (g : GraphDen) : Prop :=
  ∀ t ∈ g, ListPredicate t.p → ∀ u ∈ g, ListPredicate u.p →
    t.o = u.o → t.o ≠ .iri rdfNil → t = u

/-- The last step of §3.2.5 requires an empty residual graph. In
particular, every rdf:first and rdf:rest must be accounted for by a
requested list. This additional condition belongs to a mapping input
as a whole, not to the scoped Table 3 pattern. -/
def CoversSlots (g : GraphDen) : Prop :=
  ∀ t ∈ g, t.p = rdfFirst ∨ t.p = rdfRest →
    ∃ h, ListHead g h ∧ ∃ a, ListPattern g h a ∧ ∃ x ∈ a.cells, t.s = .bnode x

/-- Sufficient conditions for readers that treat reserved predicates
only in their intended roles. This is stronger than SeparateLists.
The general parsing relation checks final consumption independently. -/
structure GraphLists (g : GraphDen) : Prop where
  family : ListFamily g (ListHead g)
  closed : ClosedSlots g (ListHead g)
  unique : UniqueHeadUse g
  covers : CoversSlots g

theorem GraphLists.separate (ok : GraphLists g) : SeparateLists g := ok.family.separate

theorem GraphLists.main_node (ok : GraphLists g) {t : Triple} (ht : t ∈ g)
    (pt : ListPredicate t.p) : t.o = .iri rdfNil ∨ ∃ x, t.o = .bnode x := by
  obtain ⟨s, hs⟩ := ok.family.total t.o ⟨t, ht, pt, rfl⟩
  generalize t.o = node at hs ⊢
  cases hs with
  | nil => exact .inl rfl
  | cons => exact .inr ⟨_, rfl⟩

/-- A cell in a list has exactly one referring main triple, even when
different predicates or subjects refer directly to the same head. -/
theorem GraphLists.cell_owner (ok : GraphLists g) {t u : Triple}
    (ht : t ∈ g) (pt : ListPredicate t.p) (hu : u ∈ g) (pu : ListPredicate u.p)
    (pa : ListPattern g t.o a) (pb : ListPattern g u.o b)
    {x : BNodeId} (ha : x ∈ a.cells) (hb : x ∈ b.cells) : t = u := by
  have same := ok.family.no_shared_tail ⟨t, ht, pt, rfl⟩ ⟨u, hu, pu, rfl⟩ pa pb ha hb
  apply ok.unique t ht pt u hu pu same.1
  intro empty
  rw [empty] at pa
  cases pa
  exact List.not_mem_nil ha

#print axioms ListPattern.at_position
#print axioms ListFamily.no_shared_tail
#print axioms ListFamily.unique
#print axioms ExactList.unique
#print axioms ExactList.mem_iff
#print axioms GraphLists.main_node
#print axioms GraphLists.cell_owner
end L4Factoidal.OWL.Mapping
