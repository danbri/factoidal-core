/-
Sufficient conditions for a fragment of OWL 2 DL with nominals,
functionality, inverse properties and unqualified cardinalities.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

The input is a single unnamed structural ontology with no version,
annotations or imports. The certificate checks §3 and §§5–11 on
already disambiguated expressions. It assumes the source grammar
and the validity of expanded IRIs, as in StructuralConditions.
A declined certificate gives no negative classification.
-/
import L4Factoidal.OWL.DLImports

namespace L4Factoidal.OWL.NominalDL
open L4Factoidal.RDF Struct Structural DL

/-- A singleton family can neither import nor share anonymous
individuals with a second ontology. -/
def family (xs : List Axiom) : Family Unit where
  doc _ := ⟨none,none,fun _ => False,fun _ => False,fun a => a ∈ xs⟩
  resolve _ := none
  apart := fun _ _ _ _ _ _ _ _ _ => rfl

theorem closure (xs : List Axiom) : (family xs).axiomSet () = (fun a => a ∈ xs) := by
  funext a
  exact propext ⟨fun ⟨_,_,h⟩ => h, fun h => ⟨(),.self,h⟩⟩

private abbrev Ids (xs : List Axiom) := images axiomId xs
private abbrev Ax := AxiomId → Prop

/-! ## Typed occurrences and declarations -/

private def ordinary (i : WfIri) : Bool :=
  [Profiles.nsRdf, Profiles.nsRdfs, Profiles.nsXsd, Profiles.nsOwl].all
    fun n => !i.val.startsWith n

private theorem fresh {i : WfIri} (h : ordinary i = true) : ¬ Reserved i := by
  rintro ⟨n,hn,t,eq⟩
  have neg := List.all_eq_true.mp h n hn
  have pos : i.val.startsWith n = true := by
    rw [String.startsWith_string_iff,eq,String.toList_append]
    exact ⟨t.toList,rfl⟩
  simp [pos] at neg

private def written (xs : List Axiom) (k : EntityKind) (i : WfIri) : Bool :=
  xs.any fun a => match a with
    | .declaration [] j n => decide (k = j ∧ i = n)
    | _ => false

private theorem written_sound {xs k i} (ok : written xs k i = true) :
    Declared (Ids xs) k i := by
  obtain ⟨a,h,hit⟩ := List.any_eq_true.mp ok
  split at hit
  · obtain ⟨rfl,rfl⟩ := of_decide_eq_true hit
    exact .inr ⟨_,_,h,rfl⟩
  · contradiction

private def name (xs : List Axiom) (i : WfIri) : Bool :=
  decide (Builtin .cls i) || (ordinary i && written xs .cls i && !decide (Builtin .datatype i))

private def role (xs : List Axiom) (i : WfIri) : Bool :=
  ordinary i && written xs .objectProperty i &&
    !decide (Builtin .objectProperty i ∨ Builtin .dataProperty i ∨ Builtin .annotationProperty i)

private def Good (ax : Ax) : EntityKind → WfIri → Prop
  | .cls, i => Permitted .cls i ∧ Declared ax .cls i ∧ ¬ Builtin .datatype i
  | .objectProperty, i => ¬ Reserved i ∧ Declared ax .objectProperty i ∧
      ¬ (Builtin .objectProperty i ∨ Builtin .dataProperty i ∨ Builtin .annotationProperty i)
  | .namedIndividual, i => ¬ Reserved i
  | _, _ => False

private theorem name_ok {xs i} (h : name xs i = true) : Good (Ids xs) .cls i := by
  simp only [name,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not] at h
  rcases h with built | ⟨⟨new,decl⟩,unused⟩
  · exact ⟨fun _ => built,.inl built,fun d => by cases built.disjoint d⟩
  · exact ⟨fun r => (fresh new r).elim,written_sound decl,unused⟩

private theorem role_ok {xs i} (h : role xs i = true) : Good (Ids xs) .objectProperty i := by
  simp only [role,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at h
  exact ⟨fresh h.1.1,written_sound h.1.2,h.2⟩

/-! ## Class expressions -/

private inductive Expr (ax : Ax) : ClassExpr → Prop
  | cls {i} : Good ax .cls i → Expr ax (.cls i)
  | one {i} : Good ax .namedIndividual i → Expr ax (.oneOf [.named i])
  | some {p c} : Good ax .objectProperty p → Expr ax c → Expr ax (.someValuesFrom (.prop p) c)
  | max {p n} : Good ax .objectProperty p → Expr ax (.maxCard n (.prop p) none)
  | exactCard {p n} : Good ax .objectProperty p → Expr ax (.exactCard n (.prop p) none)

private def expr (xs : List Axiom) : ClassExpr → Bool
  | .cls i => name xs i
  | .oneOf [.named i] => ordinary i
  | .someValuesFrom (.prop p) c => role xs p && expr xs c
  | .maxCard _ (.prop p) none | .exactCard _ (.prop p) none => role xs p
  | _ => false

private theorem expr_ok {xs c} (ok : expr xs c = true) : Expr (Ids xs) c := by
  unfold expr at ok
  split at ok
  · exact .cls (name_ok ok)
  · exact .one (fresh ok)
  · obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp ok
    exact .some (role_ok r) (expr_ok s)
  · exact .max (role_ok ok)
  · exact .exactCard (role_ok ok)
  · contradiction
termination_by c

variable {ax : Ax} {c : ClassExpr} {V : Type} (D : DS.DatatypeMap V)

private theorem Expr.arity (h : Expr ax c) : Arity.expr c := by
  induction h <;> rw [Arity.expr_iff] <;> simp_all [classView,Arity.exprRoot,Arity.One,members]

private theorem Expr.logical (h : Expr ax c) : DS.Scope.expr (allNames D) c := by
  induction h <;> rw [DS.Scope.expr] <;> simp_all [DS.Scope.prop,allNames]

private theorem Expr.positions (h : Expr ax c) (simple : ∀ p, Simple ax p) :
    Position.InClass Position.topDataRoot (classId c) ∧
    Position.InClass (Position.simpleRoot (Simple ax)) (classId c) ∧
    Position.InClass Anon.ClassPositions (classId c) := by
  induction h <;> rw [Position.inClass_iff, Position.inClass_iff, Position.inClass_iff] <;>
    simp_all [classView,Position.topDataRoot,Position.simpleRoot,Anon.ClassPositions,
      Anon.Named,members]

private theorem inside {P : ClassHead → Prop}
    (h : Datatype.Contains (Arity.node classView) P (classId c)) :
    P (classView c).label ∨ ∃ d, (classView c).children d ∧
      Datatype.Contains (Arity.node classView) P (classId d) := by
  cases h with
  | here test => exact .inl test
  | child edge occ =>
    obtain ⟨d,hd,rfl⟩ := edge
    exact .inr ⟨d,hd,occ⟩

private theorem Expr.body (ok : Expr ax c) {k i} (h : Entity.inClass k i (classId c)) :
    Good ax k i := by
  induction ok <;> have occ := inside h <;>
    simp [classView,Entity.atClass,members] at occ
  · obtain ⟨rfl,rfl⟩ := occ
    assumption
  · obtain ⟨rfl,rfl⟩ := occ
    assumption
  · exact ‹Entity.inClass k i _ → Good ax k i› occ

private theorem Expr.noData (ok : Expr ax c) {i} (h : Datatype.inClass (classId c) i) :
    False := by
  induction ok <;> have occ := inside h <;>
    simp [classView,Datatype.classLabel] at occ
  exact ‹Datatype.inClass _ i → False› occ

private theorem Expr.uses (ok : Expr ax c) {p} (h : ClassUses p (classId c)) :
    ∃ i, p = .prop i ∧ Good ax .objectProperty i := by
  induction ok <;> cases h with
  | here test =>
    change headUses p (classView _).label at test
    simp [classView,headUses] at test
    all_goals exact ⟨_,test,by assumption⟩
  | child edge occ =>
    obtain ⟨d,hd,rfl⟩ := edge
    change (classView _).children d at hd
    simp [classView] at hd
    all_goals subst d; exact ‹ClassUses p _ → _› occ

private theorem Expr.role (ok : Expr ax c) {i}
    (h : ClassUses (.prop i) (classId c) ∨ ClassUses (.inverse i) (classId c)) :
    Good ax .objectProperty i := by
  rcases h with h | h
  · obtain ⟨j,eq,hj⟩ := ok.uses h
    exact (ObjPropExpr.prop.inj eq).symm ▸ hj
  · obtain ⟨_,eq,_⟩ := ok.uses h
    contradiction

/-! ## Axioms -/

/-- A syntactic distinction sufficient to witness two different
structural identities. -/
private def shape : ClassHead → Nat
  | .cls _ => 0
  | .oneOf _ => 1
  | .someValuesFrom _ => 2
  | .maxCard .. => 3
  | .exactCard .. => 4
  | _ => 5

private inductive Row (ax : Ax) : Axiom → Prop
  | cls {i} : Good ax .cls i → Row ax (.declaration [] .cls i)
  | obj {i} : Good ax .objectProperty i → Row ax (.declaration [] .objectProperty i)
  | functional {i} : Good ax .objectProperty i →
      Row ax (.objectPropertyCharacteristic [] .functional (.prop i))
  | inverse {i j} : Good ax .objectProperty i → Good ax .objectProperty j →
      Row ax (.inverseObjectProperties [] (.prop i) (.prop j))
  | domain {i c} : Good ax .objectProperty i → Expr ax c →
      Row ax (.objectPropertyDomain [] (.prop i) c)
  | range {i c} : Good ax .objectProperty i → Expr ax c →
      Row ax (.objectPropertyRange [] (.prop i) c)
  | member {i c} : Good ax .namedIndividual i → Expr ax c →
      Row ax (.classAssertion [] c (.named i))
  | equiv {c d} : Expr ax c → Expr ax d → classId c ≠ classId d →
      Row ax (.equivalentClasses [] [c,d])

private def row (xs : List Axiom) : Axiom → Bool
  | .declaration [] .cls i => name xs i
  | .declaration [] .objectProperty i
  | .objectPropertyCharacteristic [] .functional (.prop i) => role xs i
  | .inverseObjectProperties [] (.prop i) (.prop j) => role xs i && role xs j
  | .objectPropertyDomain [] (.prop i) c
  | .objectPropertyRange [] (.prop i) c => role xs i && expr xs c
  | .classAssertion [] c (.named i) => ordinary i && expr xs c
  | .equivalentClasses [] [c,d] =>
    expr xs c && expr xs d && decide (shape (classView c).label ≠ shape (classView d).label)
  | _ => false

/-- A sufficient test. The entire list supplies the declaration set. -/
def check (xs : List Axiom) : Bool := xs.all (row xs)

/-- Reordering and repeated written axioms do not affect the test. -/
theorem check_congr {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    check xs = check ys := by
  have decl : written xs = written ys := by
    funext k i
    apply Bool.eq_iff_iff.mpr
    simp only [written,List.any_eq_true,same]
  have cl : name xs = name ys := by funext i; simp only [name,decl]
  have op : role xs = role ys := by funext i; simp only [role,decl]
  have e : expr xs = expr ys := by
    funext c
    induction c using expr.induct <;> simp_all only [expr]
  have eq : row xs = row ys := by
    funext a
    unfold row
    rw [cl,op,e]
  apply Bool.eq_iff_iff.mpr
  simp only [check,List.all_eq_true,eq,same]

variable {a : Axiom} {xs : List Axiom}

private theorem row_ok (h : row xs a = true) : Row (Ids xs) a := by
  unfold row at h
  split at h <;> try simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  · exact .cls (name_ok h)
  · exact .obj (role_ok h)
  · exact .functional (role_ok h)
  · exact .inverse (role_ok h.1) (role_ok h.2)
  · exact .domain (role_ok h.1) (expr_ok h.2)
  · exact .range (role_ok h.1) (expr_ok h.2)
  · exact .member (fresh h.1) (expr_ok h.2)
  · exact .equiv (expr_ok h.1.1) (expr_ok h.1.2) fun eq =>
      h.2 (congrArg shape ((classId_eq_iff _ _).mp eq).1)
  · contradiction

private theorem Row.arity (h : Row ax a) : Arity.axiom a := by
  cases h with
  | equiv c d ne =>
    refine ⟨trivial, (Arity.classGroup_images _).mpr
      ⟨⟨_,List.mem_cons_self,_,List.mem_cons_of_mem _ List.mem_cons_self,ne⟩,?_⟩⟩
    simpa using And.intro c.arity d.arity
  | domain _ c | range _ c | member _ c => exact ⟨trivial,c.arity⟩
  | _ => exact ⟨trivial,trivial⟩

private theorem Row.logical (h : Row ax a) : DS.Scope.axiom (allNames D) a := by
  cases h with
  | equiv c d _ => simpa [DS.Scope.axiom] using And.intro (c.logical D) (d.logical D)
  | domain _ c | range _ c => exact ⟨trivial,c.logical D⟩
  | member _ c => exact ⟨c.logical D,trivial⟩
  | inverse => exact ⟨trivial,trivial⟩
  | _ => trivial

private theorem Row.onAxioms (h : Row ax a) : AxiomAnnotations D (axiomId a) := by
  cases h <;> simp [AxiomAnnotations,Datatype.annotations,axiomId,images,image,members]

private theorem Row.entity (h : Row ax a) {k i} (use : Entity.inAxiom (axiomId a) k i) :
    Good ax k i := by
  cases h <;> cases k <;>
    simp [Entity.inAxiom,Entity.inBody,Entity.annotationUse,Entity.annotationBody,
      Datatype.inAxiom,Datatype.inBody,Datatype.annotations,Uses,axiomId,images,image,members] at use
  all_goals repeat' (apply Or.elim use <;> clear use <;> intro use)
  all_goals first
    | subst i; assumption
    | refine Expr.body ?_ use; assumption
    | refine (Expr.noData (ax := ax) ?_ use).elim; assumption
    | refine Expr.role ?_ (.inl use); assumption
    | refine Expr.role ?_ (.inr use); assumption

private theorem Row.positions (h : Row ax a) (simple : ∀ p, Simple ax p) :
    Position.topDataAxiom (axiomId a) ∧
    Position.EveryClass (Position.InClass Position.topDataRoot) (axiomId a) ∧
    Position.simpleAxiom (Simple ax) (axiomId a) ∧
    Position.EveryClass (Position.InClass (Position.simpleRoot (Simple ax))) (axiomId a) ∧
    Anon.Positions (axiomId a) := by
  cases h with
  | domain _ c | range _ c | member _ c =>
    obtain ⟨x,y,z⟩ := c.positions simple
    exact ⟨trivial,x,trivial,y,trivial,z⟩
  | equiv c d _ =>
    obtain ⟨x,y,z⟩ := c.positions simple
    obtain ⟨u,v,w⟩ := d.positions simple
    simp [Position.topDataAxiom,Position.EveryClass,Position.simpleAxiom,Anon.Positions,
      Anon.AxiomPositions,axiomId,images,image,members]
    exact ⟨by rintro _ (rfl | rfl) <;> assumption, by rintro _ (rfl | rfl) <;> assumption,
      by rintro _ (rfl | rfl) <;> assumption⟩
  | functional => exact ⟨trivial,trivial,simple _,trivial,trivial,trivial⟩
  | _ => exact ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩

/-! ## The whole axiom closure -/

private def Blocked : AxiomId → Prop
  | .subObjectPropertyOf .. | .objectPropertyCharacteristic _ .transitive _
  | .objectPropertyAssertion .. | .datatypeDefinition .. | .declaration _ .namedIndividual _ => True
  | _ => False

private theorem excludes (h : check xs = true) {a : AxiomId} (mem : Ids xs a) : ¬ Blocked a := by
  obtain ⟨w,hw,rfl⟩ := mem
  have r := row_ok (List.all_eq_true.mp h w hw)
  cases r <;> exact id

private theorem occurs (h : check xs = true) {k i} (mem : Occurs (Ids xs) k i) :
    Good (Ids xs) k i := by
  obtain ⟨_,⟨a,ha,rfl⟩,use⟩ := mem
  exact (row_ok (List.all_eq_true.mp h a ha)).entity use

private theorem simple (h : check xs = true) (p : ObjPropExpr) : Simple (Ids xs) p := by
  have no (q : ObjPropExpr) : ¬ Generated (Ids xs) q := by
    rintro ⟨_,ht | ⟨_,_,hc⟩⟩
    · exact excludes h ht trivial
    · exact excludes h hc trivial
  intro q path composite
  rcases composite with rfl | rfl | gen | gen
  · exact (occurs h (Occurs.object_iff.mpr path.ends.1)).2.2 (.inl (.inl rfl))
  · exact (occurs h (Occurs.object_iff.mpr path.ends.1)).2.2 (.inl (.inr rfl))
  · exact no _ gen
  · exact no _ gen

private theorem typed (h : check xs = true) : Typing (Ids xs) := by
  have explicit {k i} (e : ∃ anns, Ids xs (.declaration anns k i)) :
      Good (Ids xs) k i := by
    obtain ⟨_,a⟩ := e
    exact occurs h (Occurs.declaration a)
  have same {k l i} (pk : PropertyKind k) (pl : PropertyKind l)
      (g : Good (Ids xs) k i) (d : Declared (Ids xs) l i) : k = l := by
    cases k <;> first | contradiction | skip
    cases l <;> first | rfl | contradiction | skip
    · rcases d with b | e
      · exact (g.2.2 (.inr (.inl b))).elim
      · exact (explicit e).elim
    · rcases d with b | e
      · exact (g.2.2 (.inr (.inr b))).elim
      · exact (explicit e).elim
  refine ⟨?_,?_,?_⟩
  · intro k i nonindividual mem
    have g := occurs h mem
    cases k <;> first | contradiction | exact g.2.1
  · rintro k l i pk pl (b | e) d
    · rcases d with b' | e'
      · exact b.disjoint b'
      · exact (same pl pk (explicit e') (.inl b)).symm
    · exact same pk pl (explicit e) d
  · rintro i c (b | e)
    · rcases c with cb | ce
      · cases cb.disjoint b
      · exact (explicit ce).2.2 b
    · exact explicit e

private theorem restrictions (h : check xs = true) : Global (Ids xs) := by
  have shapes (w : Axiom) (mem : w ∈ xs) :=
    (row_ok (List.all_eq_true.mp h w mem)).positions (simple h)
  have noJoins (a : AxiomId) (ha : Ids xs a) (x y : Individual) : ¬ Anon.Joins x y a := by
    have no := excludes h ha
    cases a <;> first | exact id | exact (no trivial).elim
  constructor
  · rintro _ ⟨w,mem,rfl⟩
    exact ⟨(shapes w mem).1,(shapes w mem).2.1⟩
  · exact ⟨fun _ occ => False.elim (occurs h (Occurs.datatype_iff.mpr occ)),
      fun _ _ => False,fun _ _ bad => bad.elim,fun _ bad => bad,
      fun _ _ _ bad => bad.elim,fun _ _ ⟨_,_,a,_⟩ => (excludes h a trivial).elim⟩
  · rintro _ ⟨w,mem,rfl⟩
    exact ⟨(shapes w mem).2.2.1,(shapes w mem).2.2.2.1⟩
  · exact regular_of_no_comparisons fun _ _ ⟨_,_,a,_⟩ => excludes h a trivial
  · refine ⟨?_,fun _ _ ⟨a,ha,e⟩ => (noJoins a ha _ _ e).elim,
        fun _ _ a _ ⟨ha,e⟩ => (noJoins a ha _ _ e).elim,
        fun x => ⟨x,.refl,fun a _ ⟨ha,_,e⟩ => (noJoins a ha _ _ e).elim⟩⟩
    rintro _ ⟨w,mem,rfl⟩
    exact (shapes w mem).2.2.2.2

/-- The five groups of global restrictions and entity typing do
not depend on the parameter supplying datatype meanings. -/
theorem closure_conditions (ok : check xs = true) :
    ClosureConditions ((family xs).identities ()) := by
  unfold Family.identities
  rw [closure]
  refine ⟨?_,typed ok,restrictions ok⟩
  intro k i occ
  have g := occurs ok occ
  cases k <;> first | contradiction | exact g.1 | exact fun r => (g.1 r).elim | exact g

theorem conditions (names : D.names = StandardDatatype) (ok : check xs = true) :
    (family xs).Conditions D () := by
  refine ⟨names,?_⟩
  rintro ⟨⟩ _
  have rows (a : Axiom) (ha : a ∈ xs) := row_ok (List.all_eq_true.mp ok _ ha)
  constructor
  · exact fun _ h => False.elim h
  · exact ⟨⟨by simp [OntologyDen.validHeader,family],by simp [family],by simp [family]⟩,
      fun a ha => (rows a ha).arity, fun a ha => (rows a ha).logical D,
      fun _ h => False.elim h,fun a ha => (rows a ha).onAxioms D⟩
  · exact closure_conditions ok

theorem undeclared (ok : check xs = true) (i : WfIri) :
    ¬ Declared ((family xs).identities ()) .namedIndividual i := by
  unfold Family.identities
  rw [closure]
  rintro (builtin | ⟨_,mem⟩)
  · exact builtin
  · exact excludes ok mem trivial

#print axioms check_congr
#print axioms closure
#print axioms closure_conditions
#print axioms conditions
#print axioms undeclared
end L4Factoidal.OWL.NominalDL
