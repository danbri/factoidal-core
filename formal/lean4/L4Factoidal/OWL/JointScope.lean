/-
OWL 2 Direct Semantics §§1, 2.1, 2.2.2 and 2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Sufficient logical scope evidence for one axiom set, after disambiguation
and import resolution. Keep any external lexical premises explicit. A
refusal of this client has no semantic polarity. Declarations, annotations,
grammar and DL global restrictions remain separate obligations.
-/
import L4Factoidal.OWL.MappingResolveDirect
import L4Factoidal.OWL.JointBinaryScope
import L4Factoidal.OWL.JointFacetScope
import L4Factoidal.OWL.JointLiteralScope

namespace L4Factoidal.OWL.JointScope
open L4Factoidal.RDF Struct DS RdfBased RdfBased.JointDatatypes

variable (o : Options)

noncomputable abbrev vocab := DL.allNames (direct o)

/-- A list presents a finite set of sufficient premises. Unsupported
inputs cannot be certified by supplying external parameters. -/
inductive Requirement
  | xml (form : String)
  | langtag (tag : String)
  | patterns
  | unsupported
  deriving Repr, DecidableEq

def Requirement.Holds : Requirement → Prop
  | .xml form => o.xml.lexical form
  | .langtag tag => o.tags.langtag tag
  | .patterns => Supports o.patterns
  | .unsupported => False

abbrev Needs := List Requirement
def Met (needs : Needs) : Prop := ∀ r ∈ needs, Requirement.Holds o r

theorem met_append {xs ys : Needs} :
    Met o (xs ++ ys) ↔ Met o xs ∧ Met o ys := by
  simp only [Met,List.mem_append,or_imp,forall_and]

theorem met_single {r : Requirement} : Met o [r] ↔ r.Holds o := by
  simp [Met]

theorem met_flatMap {α : Type} {xs : List α} {f : α → Needs} :
    Met o (xs.flatMap f) ↔ ∀ x ∈ xs, Met o (f x) := by
  constructor
  · exact fun h x hx r hr => h r (List.mem_flatMap.mpr ⟨x,hx,hr⟩)
  · intro h r hr
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp hr
    exact h x hx r hm

private theorem refuse (h : Met o [.unsupported]) : False := h .unsupported (by simp)

private def require (b : Bool) : Needs := if b then [] else [.unsupported]

private theorem required {b : Bool} (h : Met o (require b)) : b = true := by
  cases b
  · exact (refuse o h).elim
  · rfl

def literalNeeds (l : WfLiteral) : Needs :=
  let s := JointLiteralScope.supportOf l
  if JointLiteralScope.check s l then
    s.xml.map .xml ++ s.tags.map .langtag
  else if JointBinaryScope.check l then [] else [.unsupported]

theorem literal_sound {l : WfLiteral} (h : Met o (literalNeeds l)) : (vocab o).literals l := by
  unfold literalNeeds at h
  dsimp only at h
  split at h
  · rename_i ok
    obtain ⟨xml,tags⟩ := (met_append o).mp h
    exact JointLiteralScope.sound o
      ⟨fun f hf => xml (.xml f) (List.mem_map_of_mem hf),
       fun t ht => tags (.langtag t) (List.mem_map_of_mem ht)⟩ ok
  · split at h
    · exact JointBinaryScope.sound o (by assumption)
    · exact (refuse o h).elim

def facetNeeds (dt f : WfIri) (l : WfLiteral) : Needs :=
  if JointFacetScope.facet false dt f l then []
  else if JointFacetScope.facet true dt f l then [.patterns]
  else [.unsupported]

theorem facet_sound {dt f : WfIri} {l : WfLiteral} (h : Met o (facetNeeds dt f l)) :
    Scope.facet (vocab o) dt f l := by
  unfold facetNeeds at h
  split at h
  · rename_i ok
    exact JointFacetScope.facet_sound o (fun ne => (Bool.false_ne_true ne).elim) ok
  · split at h
    · rename_i ok
      exact JointFacetScope.facet_sound o (fun _ => (met_single o).mp h) ok
    · exact (refuse o h).elim

mutual
def range : DataRange → Needs
  | .datatype _ => []
  | .intersection ds | .union ds => ranges ds
  | .complement d => range d
  | .oneOf ls => ls.flatMap literalNeeds
  | .restriction t fs =>
      require (decide (t ∈ VocabularyTables.datatypeNames)) ++
        fs.flatMap fun p => facetNeeds t p.1 p.2
def ranges : List DataRange → Needs
  | [] => []
  | d :: ds => range d ++ ranges ds
end

mutual
theorem range_sound : ∀ d, Met o (range d) → Scope.range (vocab o) d
  | .datatype _,_ => by rw [Scope.range]; exact True.intro
  | .intersection ds,h | .union ds,h => by
    rw [Scope.range]
    exact ranges_sound ds h
  | .complement d,h => by rw [Scope.range]; exact range_sound d h
  | .oneOf ls,h => by
    rw [Scope.range]
    rw [range,met_flatMap] at h
    exact fun l hl => literal_sound o (h l hl)
  | .restriction t fs,h => by
    rw [Scope.range]
    rw [range,met_append,met_flatMap] at h
    exact ⟨(standard o t).mpr (of_decide_eq_true (required o h.1)),
      fun p hp => facet_sound o (h.2 p hp)⟩

theorem ranges_sound : ∀ ds, Met o (ranges ds) → ∀ d ∈ ds, Scope.range (vocab o) d
  | [],_ => by simp
  | d :: ds,h => by
    rw [ranges,met_append] at h
    intro u hu
    rcases List.mem_cons.mp hu with eq | mem
    · exact eq ▸ range_sound d h.1
    · exact ranges_sound ds h.2 u mem
end

private theorem prop_scope (p : ObjPropExpr) : Scope.prop (vocab o) p := by
  cases p <;> exact True.intro

mutual
def expr : ClassExpr → Needs
  | .cls _ | .oneOf _ | .hasValue .. | .hasSelf _ => []
  | .intersection cs | .union cs => expressions cs
  | .complement c | .someValuesFrom _ c | .allValuesFrom _ c => expr c
  | .minCard _ _ c | .maxCard _ _ c | .exactCard _ _ c => qualifier c
  | .dataSomeValuesFrom ps d | .dataAllValuesFrom ps d => require (ps.length == 1) ++ range d
  | .dataHasValue _ l => literalNeeds l
  | .dataMinCard _ _ d | .dataMaxCard _ _ d | .dataExactCard _ _ d =>
      d.toList.flatMap range
def expressions : List ClassExpr → Needs
  | [] => []
  | c :: cs => expr c ++ expressions cs
def qualifier : Option ClassExpr → Needs
  | none => []
  | some c => expr c
end

mutual
theorem expr_sound : ∀ c, Met o (expr c) → Scope.expr (vocab o) c
  | .cls _,_ => by rw [Scope.expr]; exact True.intro
  | .oneOf _,_ => by rw [Scope.expr]; exact fun _ _ => True.intro
  | .hasValue ..,_ => by rw [Scope.expr]; exact ⟨prop_scope o _,True.intro⟩
  | .hasSelf _,_ => by rw [Scope.expr]; exact prop_scope o _
  | .intersection cs,h | .union cs,h => by
    rw [Scope.expr]
    exact expressions_sound cs h
  | .complement c,h => by rw [Scope.expr]; exact expr_sound c h
  | .someValuesFrom _ c,h | .allValuesFrom _ c,h => by
    rw [Scope.expr]
    exact ⟨prop_scope o _,expr_sound c h⟩
  | .minCard _ _ c,h | .maxCard _ _ c,h | .exactCard _ _ c,h => by
    rw [Scope.expr]
    exact ⟨prop_scope o _,qualifier_sound c h⟩
  | .dataSomeValuesFrom ps d,h | .dataAllValuesFrom ps d,h => by
    rw [Scope.expr]
    rw [expr, met_append] at h
    obtain ⟨size,ok⟩ := h
    exact ⟨beq_iff_eq.mp (required o size),fun _ _ => True.intro,range_sound o d ok⟩
  | .dataHasValue _ l,h => by
    rw [Scope.expr]
    exact ⟨True.intro,literal_sound o h⟩
  | .dataMinCard _ _ d,h | .dataMaxCard _ _ d,h | .dataExactCard _ _ d,h => by
    rw [Scope.expr]
    rw [expr,met_flatMap] at h
    exact ⟨True.intro,fun r hr => range_sound o r (h r (by simpa using hr))⟩

theorem expressions_sound : ∀ cs, Met o (expressions cs) → ∀ c ∈ cs, Scope.expr (vocab o) c
  | [],_ => by simp
  | c :: cs,h => by
    rw [expressions,met_append] at h
    obtain ⟨hc,hs⟩ := h
    intro d hd
    rcases List.mem_cons.mp hd with eq | mem
    · exact eq ▸ expr_sound c hc
    · exact expressions_sound cs hs d mem

theorem qualifier_sound : ∀ oc, Met o (qualifier oc) → ∀ c ∈ oc, Scope.expr (vocab o) c
  | none,_ => by simp
  | some c,h => by
    intro d hd
    exact Option.some.inj hd ▸ expr_sound c h
end

def axiomNeeds : Axiom → Needs
  | .subClassOf _ c d => expr c ++ expr d
  | .equivalentClasses _ cs | .disjointClasses _ cs | .disjointUnion _ _ cs => expressions cs
  | .objectPropertyDomain _ _ c | .objectPropertyRange _ _ c | .dataPropertyDomain _ _ c
  | .hasKey _ c _ _ | .classAssertion _ c _ => expr c
  | .dataPropertyRange _ _ d | .datatypeDefinition _ _ d => range d
  | .dataPropertyAssertion _ _ _ l | .negativeDataPropertyAssertion _ _ _ l => literalNeeds l
  | _ => []

theorem axiom_sound : ∀ a, Met o (axiomNeeds a) → Scope.axiom (vocab o) a
  | .declaration ..,_ | .annotationAssertion ..,_ | .subAnnotationPropertyOf ..,_
  | .annotationPropertyDomain ..,_ | .annotationPropertyRange ..,_ => True.intro
  | .subClassOf _ c d,h => by
    rw [Scope.axiom]
    rw [axiomNeeds,met_append] at h
    obtain ⟨hc,hd⟩ := h
    exact ⟨expr_sound o c hc,expr_sound o d hd⟩
  | .equivalentClasses _ cs,h | .disjointClasses _ cs,h => expressions_sound o cs h
  | .disjointUnion _ _ cs,h => by rw [Scope.axiom]; exact ⟨True.intro,expressions_sound o cs h⟩
  | .subObjectPropertyOf _ (.single p) q,_ | .inverseObjectProperties _ p q,_ => by
    rw [Scope.axiom]
    exact ⟨prop_scope o p,prop_scope o q⟩
  | .subObjectPropertyOf _ (.chain _) q,_ => by
    rw [Scope.axiom]
    exact ⟨fun p _ => prop_scope o p,prop_scope o q⟩
  | .equivalentObjectProperties ..,_ | .disjointObjectProperties ..,_ => by
    rw [Scope.axiom]
    exact fun p _ => prop_scope o p
  | .objectPropertyDomain _ p c,h | .objectPropertyRange _ p c,h => by
    rw [Scope.axiom]
    exact ⟨prop_scope o p,expr_sound o c h⟩
  | .objectPropertyCharacteristic _ _ p,_ => prop_scope o p
  | .subDataPropertyOf ..,_ => by rw [Scope.axiom]; exact ⟨True.intro,True.intro⟩
  | .equivalentDataProperties ..,_ | .disjointDataProperties ..,_
  | .sameIndividual ..,_ | .differentIndividuals ..,_ => by
    rw [Scope.axiom]
    exact fun _ _ => True.intro
  | .dataPropertyDomain _ _ c,h => by rw [Scope.axiom]; exact ⟨True.intro,expr_sound o c h⟩
  | .dataPropertyRange _ _ d,h | .datatypeDefinition _ _ d,h => by
    rw [Scope.axiom]
    exact ⟨True.intro,range_sound o d h⟩
  | .functionalDataProperty ..,_ => True.intro
  | .hasKey _ c _ _,h => by
    rw [Scope.axiom]
    exact ⟨expr_sound o c h,fun p _ => prop_scope o p,fun _ _ => True.intro⟩
  | .classAssertion _ c _,h => by rw [Scope.axiom]; exact ⟨expr_sound o c h,True.intro⟩
  | .objectPropertyAssertion _ p _ _,_ | .negativeObjectPropertyAssertion _ p _ _,_ => by
    rw [Scope.axiom]
    exact ⟨prop_scope o p,True.intro,True.intro⟩
  | .dataPropertyAssertion _ _ _ l,h | .negativeDataPropertyAssertion _ _ _ l,h => by
    rw [Scope.axiom]
    exact ⟨True.intro,True.intro,literal_sound o h⟩

def requirements (p : Struct.Ontology) : Needs := (p.axioms.flatMap axiomNeeds).eraseDups

/-- Semantics observes membership, independently of the order and number
of occurrences of either the axioms or the resulting premises. -/
theorem requirements_congr {p q : Struct.Ontology} (same : ∀ a, a ∈ p.axioms ↔ a ∈ q.axioms)
    (r : Requirement) : r ∈ requirements p ↔ r ∈ requirements q := by
  simp only [requirements,List.mem_eraseDups,List.mem_flatMap,same]

theorem scope {p : Struct.Ontology} (h : Met o (requirements p)) :
    StructuralCheck.InScope (vocab o) p := by
  intro a ha
  apply axiom_sound o a
  intro r hr
  exact h r (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨a,ha,hr⟩))

/-- The Boolean client certifies scope for every choice of the external
parameters. Use `scope` to supply specific lexical judgements instead. -/
def literal (l : WfLiteral) : Bool := (literalNeeds l).isEmpty
def facet (dt f : WfIri) (l : WfLiteral) : Bool := (facetNeeds dt f l).isEmpty
def checkAxiom (a : Axiom) : Bool := (axiomNeeds a).isEmpty
def check (p : Struct.Ontology) : Bool := (requirements p).isEmpty

theorem check_congr {p q : Struct.Ontology} (same : ∀ a, a ∈ p.axioms ↔ a ∈ q.axioms) :
    check p = check q := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,List.isEmpty_iff,List.eq_nil_iff_forall_not_mem,requirements_congr same]

theorem of_check {p : Struct.Ontology} (ok : check p = true) : Met o (requirements p) := by
  simp [Met,List.isEmpty_iff.mp ok]

theorem sound {p : Struct.Ontology} (ok : check p = true) : StructuralCheck.InScope (vocab o) p :=
  scope o (of_check o ok)

theorem family_of_met {r : Mapping.Resolve.Retrieval} {start : WfIri}
    {p : Mapping.Resolve.Result r start} (ok : Met o (requirements p.logical)) :
    ∀ a, p.family.axiomSet p.root a → Scope.axiom (vocab o) a := by
  rw [← p.logical_eq]
  exact scope o ok

theorem family {r : Mapping.Resolve.Retrieval} {start : WfIri}
    {p : Mapping.Resolve.Result r start} (ok : check p.logical = true) :
    ∀ a, p.family.axiomSet p.root a → Scope.axiom (vocab o) a :=
  family_of_met o (p := p) (of_check o ok)

#print axioms family_of_met
#print axioms literal_sound
#print axioms facet_sound
#print axioms range_sound
#print axioms expr_sound
#print axioms axiom_sound
#print axioms requirements_congr
#print axioms check_congr
#print axioms sound
#print axioms scope
#print axioms family
end L4Factoidal.OWL.JointScope
