/-
OWL 2 Structural Specification §§3, 5, 7–11 (2012).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

A sufficient fragment of the DL conditions for data property declarations,
enumerated ranges, unary universal restrictions with enumerated fillers,
unqualified minimum cardinalities and ground assertions.
All conditions concern the set of written axioms or their structural
identities. The separate scope premise supplies lexical validity under
the chosen datatype map. This criterion makes no claim of necessity.
-/
import L4Factoidal.OWL.StructuralConditions

namespace L4Factoidal.OWL.DataEnumerationDL
open L4Factoidal.RDF Struct Structural DL

/-- The fragment uses ordinary declared data properties. Built-ins still
contribute implicit declarations when checking for conflicting types. -/
structure Property (ax : AxiomId → Prop) (p : WfIri) : Prop where
  ordinary : ¬ Reserved p
  declared : Declared ax .dataProperty p
  notTop : p ≠ DS.topData
  notObject : ¬ Builtin .objectProperty p
  notAnnotation : ¬ Builtin .annotationProperty p

inductive Row (ax : AxiomId → Prop) : Axiom → Prop where
  | prop {p} : Property ax p → Row ax (.declaration [] .dataProperty p)
  | individual {i} : ¬ Reserved i → Row ax (.declaration [] .namedIndividual i)
  | member {c i} : Builtin .cls c → ¬ Reserved i →
      Row ax (.classAssertion [] (.cls c) (.named i))
  | minCard {n p i} : Property ax p → ¬ Reserved i →
      Row ax (.classAssertion [] (.dataMinCard n p none) (.named i))
  | allValues {p i ls} : Property ax p → ¬ Reserved i → ls ≠ [] →
      (∀ l ∈ ls, StandardDatatype (literalId l).1.1) →
      Row ax (.classAssertion [] (.dataAllValuesFrom [p] (.oneOf ls)) (.named i))
  | range {p ls} : Property ax p → ls ≠ [] →
      (∀ l ∈ ls, StandardDatatype (literalId l).1.1) →
      Row ax (.dataPropertyRange [] p (.oneOf ls))
  | assertion {p i l} : Property ax p → ¬ Reserved i →
      StandardDatatype (literalId l).1.1 →
      Row ax (.dataPropertyAssertion [] p (.named i) l)

variable {ax : AxiomId → Prop} {a : Axiom} {k : EntityKind} {i : WfIri}

private def Good (ax : AxiomId → Prop) : EntityKind → WfIri → Prop
  | .cls, c => Builtin .cls c
  | .dataProperty, p => Property ax p
  | .namedIndividual, n => ¬ Reserved n
  | .datatype, d => StandardDatatype d
  | _, _ => False

private theorem leaf {c : ClassExpr} {P : ClassHead → Prop}
    (empty : ∀ d, ¬ (classView c).children d)
    (h : Datatype.Contains (Arity.node classView) P (classId c)) :
    P (classView c).label := by
  cases h with
  | here test => exact test
  | child edge _ =>
    obtain ⟨d,hd,_⟩ := edge
    exact (empty d hd).elim

private theorem rangeType {ls : List WfLiteral}
    (typed : ∀ l ∈ ls, StandardDatatype (literalId l).1.1)
    (use : Datatype.inRange (rangeId (.oneOf ls)) i) : StandardDatatype i := by
  cases use with
  | here test =>
    change ∃ l, images literalId ls l ∧ i = l.1.1 at test
    obtain ⟨_,⟨l,mem,rfl⟩,rfl⟩ := test
    exact typed l mem
  | child edge _ =>
    obtain ⟨_,absurd,_⟩ := edge
    exact absurd.elim

private theorem Row.entity (h : Row ax a) (use : Entity.inAxiom (axiomId a) k i) :
    Good ax k i := by
  cases h <;> cases k <;>
    simp [Entity.inAxiom,Entity.inBody,Entity.annotationUse,Entity.annotationBody,
      Datatype.inAxiom,Datatype.inBody,Datatype.annotations,Uses,axiomId,images,image,members] at use
  all_goals repeat' (apply Or.elim use <;> clear use <;> intro use)
  all_goals first
    | subst i; assumption
    | exact rangeType (by assumption) use
    | have test := leaf (fun _ => id) use
      simp [classView,Entity.atClass,Datatype.classLabel] at test <;>
        first | subst i; assumption | exact rangeType (by assumption) test
    | cases use with
      | here test => exact False.elim test
      | child edge _ =>
        obtain ⟨_,absurd,_⟩ := edge
        exact False.elim absurd

/-- Sufficiency.
Says: a nonempty presentation supplies the one literal identity
required by Figure 6, even if several entries are identical.
Does not say: the literal values are distinct or lexically valid. -/
private theorem oneOfArity {ls : List WfLiteral} (nonempty : ls ≠ []) :
    Arity.range (.oneOf ls) := by
  refine (Arity.range_iff _).mpr ⟨?_,fun _ h => False.elim h⟩
  obtain ⟨l,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  exact ⟨_,l,mem,rfl⟩

private theorem Row.arity (h : Row ax a) : Arity.axiom a := by
  cases h with
  | member | minCard =>
    refine ⟨trivial, (Arity.expr_iff _).mpr ?_⟩
    simp [classView,Arity.exprRoot]
  | allValues _ _ nonempty _ =>
    exact ⟨trivial,(Arity.expr_iff _).mpr ⟨⟨rfl,oneOfArity nonempty⟩,fun _ h => False.elim h⟩⟩
  | range _ nonempty _ => exact ⟨trivial,oneOfArity nonempty⟩
  | _ => exact ⟨trivial,trivial⟩

private theorem Row.positions (h : Row ax a) :
    Position.topDataAxiom (axiomId a) ∧
    Position.EveryClass (Position.InClass Position.topDataRoot) (axiomId a) ∧
    Position.simpleAxiom (Simple ax) (axiomId a) ∧
    Position.EveryClass (Position.InClass (Position.simpleRoot (Simple ax))) (axiomId a) ∧
    Anon.Positions (axiomId a) := by
  cases h with
  | prop p | range p _ _ | assertion p _ _ =>
    exact ⟨p.notTop,trivial,trivial,trivial,trivial,trivial⟩
  | individual => exact ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩
  | member | minCard | allValues =>
    refine ⟨trivial,(Position.inClass_iff _ _).mpr ?_,trivial,
      (Position.inClass_iff _ _).mpr ?_,trivial,(Position.inClass_iff _ _).mpr ?_⟩
    all_goals refine ⟨?_,fun _ e => False.elim e⟩
    all_goals first
      | trivial
      | exact Property.notTop (by assumption)
      | simp only [classView,Position.topDataRoot,List.mem_singleton]
        exact Ne.symm (Property.notTop (by assumption))

variable {xs : Axiom → Prop}

/-- Local shape evidence refers to declarations anywhere in the set. -/
def Rows (xs : Axiom → Prop) : Prop :=
  ∀ a, xs a → Row (image axiomId xs) a

private theorem Rows.occurs (h : Rows xs) (occ : Occurs (image axiomId xs) k i) :
    Good (image axiomId xs) k i := by
  obtain ⟨_,⟨a,ha,rfl⟩,use⟩ := occ
  exact (h a ha).entity use

private theorem Rows.typing (h : Rows xs) : Typing (image axiomId xs) := by
  have explicit {k i} (e : ∃ anns, image axiomId xs (.declaration anns k i)) :
      Good (image axiomId xs) k i := by
    obtain ⟨_,d⟩ := e
    exact h.occurs (Occurs.declaration d)
  have same {k l i} (pk : PropertyKind k) (pl : PropertyKind l)
      (g : Good (image axiomId xs) k i) (d : Declared (image axiomId xs) l i) : k = l := by
    cases k <;> first | contradiction | skip
    change Property _ _ at g
    cases l <;> first | rfl | contradiction | skip
    · exact (d.elim g.notObject explicit).elim
    · exact (d.elim g.notAnnotation explicit).elim
  refine ⟨?_,?_,?_⟩
  · intro k i nonindividual mem
    have g := h.occurs mem
    cases k <;> first | contradiction | exact .inl g | exact .inl (.inr g) | exact g.declared
  · rintro k l i pk pl (b | e) d
    · rcases d with b' | e'
      · exact b.disjoint b'
      · exact (same pl pk (explicit e') (.inl b)).symm
    · exact same pk pl (explicit e) d
  · intro i c d
    have cls : Builtin .cls i := c.elim id explicit
    have dt : Builtin .datatype i := d.elim id (fun e => .inr (explicit e))
    cases cls.disjoint dt

private def Excluded : AxiomId → Prop
  | .subObjectPropertyOf .. | .objectPropertyAssertion .. | .datatypeDefinition .. => True
  | _ => False

private theorem Rows.excludes (h : Rows xs) {key : AxiomId}
    (mem : image axiomId xs key) : ¬ Excluded key := by
  obtain ⟨w,hw,rfl⟩ := mem
  cases h w hw <;> exact id

private theorem Rows.restrictions (h : Rows xs) : Global (image axiomId xs) := by
  have noJoins (a : AxiomId) (ha : image axiomId xs a) (x y : Individual) :
      ¬ Anon.Joins x y a := by
    obtain ⟨w,hw,rfl⟩ := ha
    cases h w hw <;> exact id
  constructor
  · rintro _ ⟨w,hw,rfl⟩
    have p := (h w hw).positions
    exact ⟨p.1,p.2.1⟩
  · constructor
    · intro d occurs
      have datatype : StandardDatatype d := h.occurs (Occurs.datatype_iff.mpr occurs)
      refine .inr (.inl ⟨fun eq => not_standard_literal (eq ▸ datatype),datatype,?_⟩)
      rintro _ ⟨mem,_,_,rfl⟩
      exact h.excludes mem trivial
    · exact Datatype.ordered_of_rank (fun _ => 0)
        fun _ _ ⟨_,_,mem,_⟩ => (h.excludes mem trivial).elim
  · rintro _ ⟨w,hw,rfl⟩
    exact (h w hw).positions.2.2.imp_right And.left
  · exact regular_of_no_comparisons fun _ _ ⟨_,_,mem,_⟩ => h.excludes mem trivial
  · refine ⟨?_,fun _ _ ⟨a,ha,e⟩ => (noJoins a ha _ _ e).elim,
        fun _ _ a _ ⟨ha,e⟩ => (noJoins a ha _ _ e).elim,
        fun x => ⟨x,.refl,fun a _ ⟨ha,_,e⟩ => (noJoins a ha _ _ e).elim⟩⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (h w hw).positions.2.2.2.2

theorem Rows.closure (h : Rows xs) : ClosureConditions (image axiomId xs) := by
  refine ⟨?_,h.typing,h.restrictions⟩
  intro k i occ
  have g := h.occurs occ
  cases k with
  | cls => exact fun _ => g
  | datatype => exact fun _ => .inr g
  | namedIndividual => exact g
  | dataProperty => exact fun r => (Property.ordinary g r).elim
  | _ => contradiction

/-- Disambiguated written syntax, well-formed IRIs and the chosen
reference interpretation of the datatype map are assumed throughout. -/
theorem Rows.source {V : Type} {D : DS.DatatypeMap V} {s : Source}
    (h : Rows s.axioms) (header : Header s) (empty : ∀ a, ¬ s.annotations a)
    (scope : ∀ a, s.axioms a → DS.Scope.axiom (allNames D) a) : SourceConditions D s := by
  refine ⟨header,fun a ha => (h a ha).arity,scope,fun _ ha => (empty _ ha).elim,?_⟩
  intro a ha
  cases h a ha <;> simp [AxiomAnnotations,Datatype.annotations,axiomId,images,image,members]

#print axioms oneOfArity
#print axioms Rows.source
#print axioms Rows.closure
end L4Factoidal.OWL.DataEnumerationDL
