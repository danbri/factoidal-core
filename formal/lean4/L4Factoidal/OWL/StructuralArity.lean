/-
OWL 2 Structural Specification, Second Edition (11 December 2012).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

§2.1, Figures 6–23 and §§7–10. Lower bounds on the UML set associations
count distinct structural objects. The ordered data-property coordinates
and subproperty expressions retain repetitions. The explicit chain syntax
also has a lower bound of its own. All OWL 2 data ranges are unary.

These conditions apply after resolving the grammar into syntax trees.
They concern multiplicities only. Vocabulary, lexical and facet validity,
declarations, the global restrictions in §11 and profiles have additional
conditions. No higher-arity data range extensions are assumed.
-/
import L4Factoidal.OWL.StructuralEquivalence

namespace L4Factoidal.OWL.Struct.Arity
open Structural

variable {α β : Type}

/-- Lower bound 1 on a set association. -/
def One (s : α → Prop) : Prop := ∃ x, s x

/-- Lower bound 2 on a set association, after taking structural identities. -/
def Two (s : α → Prop) : Prop := ∃ x, s x ∧ ∃ y, s y ∧ x ≠ y

theorem two_images_iff (f : α → β) (xs : List α) :
    Two (images f xs) ↔ ∃ x ∈ xs, ∃ y ∈ xs, f x ≠ f y := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ne⟩
    exact ⟨x, hx, y, hy, ne⟩
  · rintro ⟨x, hx, y, hy, ne⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ne⟩

/-! ## Recursive associations -/

/-- Read the constructor and the set of immediate child identities
from a structural identity. The §2.1 matching theorem shows that
choosing another written representative gives exactly the same view. -/
def node (v : α → View α β) :
    Quotient (View.setoid v) → View (Quotient (View.setoid v)) β :=
  Quotient.lift
    (fun a => ⟨(v a).label, image (View.identity v) (v a).children⟩)
    (by
      intro a b h
      have eq : View.identity v a = View.identity v b := @Quotient.sound _ (View.setoid v) a b h
      obtain ⟨head, children⟩ := (View.identity_eq_iff v a b).mp eq
      rw [head, children])

/-- Every node reachable from the root must meet its constructor's
condition. A set closed under taking children witnesses this fact. -/
def AllNodes (view : α → View α β) (condition : β → (α → Prop) → Prop) (root : α) : Prop :=
  ∃ S : α → Prop, S root ∧ ∀ a, S a →
    condition (view a).label (view a).children ∧ ∀ b, (view a).children b → S b

private theorem unfoldNodes {v : α → View α β} {c : β → (α → Prop) → Prop} {x : α}
    (h : AllNodes v c x) :
    c (v x).label (v x).children ∧ ∀ y, (v x).children y → AllNodes v c y := by
  obtain ⟨S, hx, closed⟩ := h
  exact ⟨(closed x hx).1, fun y hy => ⟨S, (closed x hx).2 y hy, closed⟩⟩

theorem allNodes_iff (v : α → View α β) (c : β → (α → Prop) → Prop) (x : α) :
    AllNodes v c x ↔ c (v x).label (v x).children ∧
      ∀ y, (v x).children y → AllNodes v c y := by
  refine ⟨unfoldNodes, fun h => ?_⟩
  refine ⟨fun y => y = x ∨ AllNodes v c y, .inl rfl, ?_⟩
  rintro y (rfl | hy)
  · exact ⟨h.1, fun z hz => .inr (h.2 z hz)⟩
  · exact ⟨(unfoldNodes hy).1, fun z hz => .inr ((unfoldNodes hy).2 z hz)⟩

/-- The local condition and all its children can also be read directly
on any written representative, including one with duplicate operands. -/
private theorem allNodes_image (v : α → View α β)
    (c : β → (Quotient (View.setoid v) → Prop) → Prop) (x : α) :
    AllNodes (node v) c (View.identity v x) ↔
      c (v x).label (image (View.identity v) (v x).children) ∧
      ∀ y, (v x).children y → AllNodes (node v) c (View.identity v y) := by
  rw [allNodes_iff]
  apply and_congr Iff.rfl
  constructor
  · exact fun h y hy => h _ ⟨y, hy, rfl⟩
  · rintro h _ ⟨y, hy, rfl⟩
    exact h y hy

/-! ## Data ranges and class expressions -/

/-- §7, Figure 6. DatatypeRestriction has at least one pair.
A union or intersection has at least two distinct ranges. -/
def rangeRoot : RangeHead → (RangeId → Prop) → Prop
  | .intersection, s | .union, s => Two s
  | .oneOf ls, _ => One ls
  | .restriction _ fs, _ => One fs
  | .datatype _, _ | .complement, _ => True

def rangeIdOk : RangeId → Prop := AllNodes (node rangeView) rangeRoot

def range (r : DataRange) : Prop := rangeIdOk (rangeId r)

theorem range_iff (r : DataRange) :
    range r ↔ rangeRoot (rangeView r).label (image rangeId (rangeView r).children) ∧
      ∀ d, (rangeView r).children d → range d :=
  allNodes_image rangeView rangeRoot r

/-- §8, Figures 7–11. Object cardinalities and data cardinalities
have zero or one qualifying filler, already encoded by Option.
The number of ordered data-property coordinates must be the arity
of the data range (§§8.4.1–2). -/
def exprRoot : ClassHead → (ClassId → Prop) → Prop
  | .intersection, s | .union, s => Two s
  | .oneOf is, _ => One is
  | .dataSomeValuesFrom ps r, _ | .dataAllValuesFrom ps r, _ =>
    ps.length = 1 ∧ rangeIdOk r
  | .dataMinCard _ _ o, _ | .dataMaxCard _ _ o, _ | .dataExactCard _ _ o, _ =>
    ∀ d ∈ o, rangeIdOk d
  | .cls _, _ | .complement, _ | .someValuesFrom _, _ | .allValuesFrom _, _
  | .hasValue .., _ | .hasSelf _, _ | .minCard .., _ | .maxCard .., _
  | .exactCard .., _ | .dataHasValue .., _ => True

def classIdOk : ClassId → Prop := AllNodes (node classView) exprRoot

def expr (c : ClassExpr) : Prop := classIdOk (classId c)

theorem expr_iff (c : ClassExpr) :
    expr c ↔ exprRoot (classView c).label (image classId (classView c).children) ∧
      ∀ d, (classView c).children d → expr d :=
  allNodes_image classView exprRoot c

theorem range_congr {r s : DataRange} (h : rangeId r = rangeId s) :
    range r ↔ range s := Iff.of_eq (congrArg rangeIdOk h)

theorem expr_congr {c d : ClassExpr} (h : classId c = classId d) :
    expr c ↔ expr d := Iff.of_eq (congrArg classIdOk h)

/-! ## Axioms and ontologies -/

def classGroup (s : ClassId → Prop) : Prop := Two s ∧ ∀ c, s c → classIdOk c

/-- §§9–10. In Figure 13 the class defined by DisjointUnion is a
separate field. The lower bound of two applies to the components.
The two key-property sets each permit zero members in Figure 18.
The additional 2012 condition in §9.5 excludes the jointly empty case.
Annotations on axioms, ontologies and other annotations have multiplicity
zero or more. Their singular property and value fields are mandatory
by construction. -/
def axiomIdOk : AxiomId → Prop
  | .subClassOf _ c d => classIdOk c ∧ classIdOk d
  | .equivalentClasses _ s | .disjointClasses _ s | .disjointUnion _ _ s => classGroup s
  | .subObjectPropertyOf _ ps _ => 1 ≤ ps.length
  | .equivalentObjectProperties _ ps | .disjointObjectProperties _ ps => Two ps
  | .objectPropertyDomain _ _ c | .objectPropertyRange _ _ c => classIdOk c
  | .equivalentDataProperties _ ps | .disjointDataProperties _ ps => Two ps
  | .dataPropertyDomain _ _ c => classIdOk c
  | .dataPropertyRange _ _ r | .datatypeDefinition _ _ r => rangeIdOk r
  | .hasKey _ c ps ds => classIdOk c ∧ (One ps ∨ One ds)
  | .sameIndividual _ is | .differentIndividuals _ is => Two is
  | .classAssertion _ c _ => classIdOk c
  | .declaration .. | .inverseObjectProperties .. | .objectPropertyCharacteristic ..
  | .subDataPropertyOf .. | .functionalDataProperty .. | .objectPropertyAssertion ..
  | .negativeObjectPropertyAssertion .. | .dataPropertyAssertion ..
  | .negativeDataPropertyAssertion .. | .annotationAssertion ..
  | .subAnnotationPropertyOf .. | .annotationPropertyDomain .. | .annotationPropertyRange .. => True

/-- §9.2.1. An explicit ObjectPropertyChain needs at least two
positions. A single expression is a different production, although
a malformed chain of length one would give the same UML sequence. -/
def chainSyntax : Axiom → Prop
  | .subObjectPropertyOf _ (.chain ps) _ => 2 ≤ ps.length
  | _ => True

def «axiom» (a : Axiom) : Prop := chainSyntax a ∧ axiomIdOk (axiomId a)

/-- §3.1. The axiom set can be empty. Version-IRI and vocabulary
constraints are independent of the arity predicates. -/
def ontology (o : OntologyDen Axiom Annotation) : Prop :=
  ∀ a, o.axioms a → Arity.axiom a

theorem axiom_congr {a b : Axiom} (ha : chainSyntax a) (hb : chainSyntax b)
    (h : axiomId a = axiomId b) : Arity.axiom a ↔ Arity.axiom b := by
  simp only [Arity.axiom, ha, hb, h]

/-- The explicit chain production can be checked while reading the
syntax. All remaining multiplicity checks factor through the ontology's
set of structural axiom identities. -/
theorem ontology_iff (o : OntologyDen Axiom Annotation) :
    ontology o ↔ (∀ a, o.axioms a → chainSyntax a) ∧
      ∀ k, (ontologyId o).axioms k → axiomIdOk k := by
  constructor
  · intro h
    refine ⟨fun a ha => (h a ha).1, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (h a ha).2
  · rintro ⟨chains, sizes⟩ a ha
    exact ⟨chains a ha, sizes _ ⟨a, ha, rfl⟩⟩

theorem ontology_congr {o p : OntologyDen Axiom Annotation}
    (ho : ∀ a, o.axioms a → chainSyntax a) (hp : ∀ a, p.axioms a → chainSyntax a)
    (h : ontologyId o = ontologyId p) : ontology o ↔ ontology p := by
  rw [ontology_iff, ontology_iff, h, and_iff_right ho, and_iff_right hp]

theorem classGroup_images (xs : List ClassExpr) :
    classGroup (images classId xs) ↔
      (∃ x ∈ xs, ∃ y ∈ xs, classId x ≠ classId y) ∧ ∀ x ∈ xs, expr x := by
  unfold classGroup
  rw [two_images_iff]
  apply and_congr Iff.rfl
  constructor
  · exact fun h x hx => h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

theorem disjoint_iff (anns : List Annotation) (xs : List ClassExpr) :
    Arity.axiom (.disjointClasses anns xs) ↔
      (∃ x ∈ xs, ∃ y ∈ xs, classId x ≠ classId y) ∧ ∀ x ∈ xs, expr x := by
  change (True ∧ classGroup (images classId xs)) ↔ _
  rw [true_and, classGroup_images]

theorem union_iff (xs : List ClassExpr) :
    expr (.union xs) ↔
      (∃ x ∈ xs, ∃ y ∈ xs, classId x ≠ classId y) ∧ ∀ x ∈ xs, expr x := by
  rw [expr_iff]
  change (Two (images classId xs) ∧ ∀ x ∈ xs, expr x) ↔ _
  rw [two_images_iff]

theorem chain_iff (anns : List Annotation) (ps : List ObjPropExpr) (q : ObjPropExpr) :
    Arity.axiom (.subObjectPropertyOf anns (.chain ps) q) ↔ 2 ≤ ps.length := by
  change (2 ≤ ps.length ∧ 1 ≤ ps.length) ↔ _
  exact ⟨And.left, fun h => ⟨h, Nat.le_trans (by decide) h⟩⟩

theorem one_members_iff (xs : List α) : One (members xs) ↔ xs ≠ [] := by
  cases xs with
  | nil => simp [One, members]
  | cons a xs => exact ⟨fun _ => by simp, fun _ => ⟨a, List.mem_cons_self⟩⟩

theorem key_iff (anns : List Annotation) (c : ClassExpr)
    (ps : List ObjPropExpr) (ds : List RDF.WfIri) :
    Arity.axiom (.hasKey anns c ps ds) ↔ expr c ∧ (ps ≠ [] ∨ ds ≠ []) := by
  change (True ∧ classIdOk (classId c) ∧ (One (members ps) ∨ One (members ds))) ↔ _
  simp only [true_and, one_members_iff, expr]

#print axioms two_images_iff
#print axioms allNodes_iff
#print axioms range_iff
#print axioms expr_iff
#print axioms axiom_congr
#print axioms ontology_iff
#print axioms ontology_congr
#print axioms classGroup_images
#print axioms disjoint_iff
#print axioms union_iff
#print axioms chain_iff
#print axioms key_iff

end L4Factoidal.OWL.Struct.Arity
