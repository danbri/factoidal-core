/-
OWL 2 Direct Semantics §§1, 2.1, 2.2.2 and 2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A sufficient, executable scope check for an already disambiguated
axiom set. It uses the vocabulary with all names and the joint map of
standard datatypes. Declarations, annotations, input grammar and DL
global restrictions are separate obligations. Resolve imports before
checking a complete family. A failed check has no semantic polarity.
-/
import L4Factoidal.OWL.MappingResolveDirect
import L4Factoidal.OWL.RdfBased.JointReadable

namespace L4Factoidal.OWL.JointScope
open L4Factoidal.RDF Struct DS RdfBased RdfBased.JointDatatypes
open Struct.DL.DatatypeVocabulary (RealFamily Bound Instant)

variable (o : Options)

noncomputable abbrev vocab := DL.allNames (direct o)

/-- Expand the OWL literal abbreviation before testing the lexical
form. External XML and language-tag judgements cannot be inferred. -/
def literal (l : WfLiteral) : Bool :=
  l.val.direction.isNone && JointReadable.check ⟨(literalTerm l).2,(literalTerm l).1⟩

theorem literal_sound {l : WfLiteral} (h : literal l = true) : (vocab o).literals l := by
  obtain ⟨dir,ok⟩ := Bool.and_eq_true_iff.mp h
  unfold DS.Vocabulary.literals DatatypeMap.value
  rw [if_pos (Option.isNone_iff_eq_none.mp dir)]
  exact JointReadable.direct_check o (t := ⟨(literalTerm l).2,(literalTerm l).1⟩) ok

/-- For the four bounds the constraining value may come from the
base datatype itself. This sufficient test does not characterise
all permitted arguments, e.g. those with another numeric datatype. -/
def facet (dt : WfIri) (f : WfIri) (l : WfLiteral) : Bool :=
  decide (Bound f.val) && (literalTerm l).1 == dt &&
  (decide (RealFamily dt.val) || (DS.Floating.format dt).isSome || decide (Instant dt.val)) &&
  literal l

theorem facet_sound {dt f : WfIri} {l : WfLiteral} (h : facet dt f l = true) :
    Scope.facet (vocab o) dt f l := by
  simp only [facet,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨bound,eq⟩,kind⟩,ok⟩ := h
  obtain ⟨z,value⟩ := literal_sound o ok
  refine ⟨True.intro,z,value,?_⟩
  have mem := DatatypeMap.value_mem value
  rw [eq] at mem
  rcases kind with ((real | ⟨k,hk⟩) | date)
  · obtain ⟨x,hx,rfl⟩ := ((numeric o).space_iff real _).mp mem
    exact (numeric o).facet_space ⟨real,bound,.inr hx⟩
  · rw [DS.Floating.format_eq_some.mp hk] at mem ⊢
    obtain ⟨x,hx,rfl⟩ := ((floating o).space_iff k _).mp mem
    exact (floating o).facet_space hx bound
  · obtain ⟨x,hx,rfl⟩ := ((time o).space_iff date _).mp mem
    exact (time o).facet_space hx bound

mutual
def range : DataRange → Bool
  | .datatype _ => true
  | .intersection ds | .union ds => ranges ds
  | .complement d => range d
  | .oneOf ls => ls.all literal
  | .restriction t fs =>
      decide (t ∈ VocabularyTables.datatypeNames) && fs.all fun p => facet t p.1 p.2
def ranges : List DataRange → Bool
  | [] => true
  | d :: ds => range d && ranges ds
end

mutual
theorem range_sound : ∀ d, range d = true → Scope.range (vocab o) d
  | .datatype _,_ => by rw [Scope.range]; exact True.intro
  | .intersection ds,h | .union ds,h => by
    rw [Scope.range]
    exact ranges_sound ds h
  | .complement d,h => by rw [Scope.range]; exact range_sound d h
  | .oneOf ls,h => by
    rw [Scope.range]
    exact fun l hl => literal_sound o (List.all_eq_true.mp h l hl)
  | .restriction t fs,h => by
    rw [Scope.range]
    obtain ⟨ht,all⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨(standard o t).mpr (of_decide_eq_true ht),
      fun p hp => facet_sound o (List.all_eq_true.mp all p hp)⟩

theorem ranges_sound : ∀ ds, ranges ds = true → ∀ d ∈ ds, Scope.range (vocab o) d
  | [],_ => by simp
  | d :: ds,h => by
    obtain ⟨hd,hs⟩ := Bool.and_eq_true_iff.mp h
    intro u hu
    rcases List.mem_cons.mp hu with eq | mem
    · exact eq ▸ range_sound d hd
    · exact ranges_sound ds hs u mem
end

private theorem prop_scope (p : ObjPropExpr) : Scope.prop (vocab o) p := by
  cases p <;> exact True.intro

mutual
def expr : ClassExpr → Bool
  | .cls _ | .oneOf _ | .hasValue .. | .hasSelf _ => true
  | .intersection cs | .union cs => expressions cs
  | .complement c | .someValuesFrom _ c | .allValuesFrom _ c => expr c
  | .minCard _ _ c | .maxCard _ _ c | .exactCard _ _ c => qualifier c
  | .dataSomeValuesFrom ps d | .dataAllValuesFrom ps d => ps.length == 1 && range d
  | .dataHasValue _ l => literal l
  | .dataMinCard _ _ d | .dataMaxCard _ _ d | .dataExactCard _ _ d => d.all range
def expressions : List ClassExpr → Bool
  | [] => true
  | c :: cs => expr c && expressions cs
def qualifier : Option ClassExpr → Bool
  | none => true
  | some c => expr c
end

mutual
theorem expr_sound : ∀ c, expr c = true → Scope.expr (vocab o) c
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
    obtain ⟨size,ok⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨beq_iff_eq.mp size,fun _ _ => True.intro,range_sound o d ok⟩
  | .dataHasValue _ l,h => by
    rw [Scope.expr]
    exact ⟨True.intro,literal_sound o h⟩
  | .dataMinCard _ _ d,h | .dataMaxCard _ _ d,h | .dataExactCard _ _ d,h => by
    rw [Scope.expr]
    exact ⟨True.intro,fun r hr => range_sound o r ((Option.all_eq_true range d).mp h r hr)⟩

theorem expressions_sound : ∀ cs, expressions cs = true → ∀ c ∈ cs, Scope.expr (vocab o) c
  | [],_ => by simp
  | c :: cs,h => by
    obtain ⟨hc,hs⟩ := Bool.and_eq_true_iff.mp h
    intro d hd
    rcases List.mem_cons.mp hd with eq | mem
    · exact eq ▸ expr_sound c hc
    · exact expressions_sound cs hs d mem

theorem qualifier_sound : ∀ oc, qualifier oc = true → ∀ c ∈ oc, Scope.expr (vocab o) c
  | none,_ => by simp
  | some c,h => by
    intro d hd
    exact Option.some.inj hd ▸ expr_sound c h
end

def checkAxiom : Axiom → Bool
  | .subClassOf _ c d => expr c && expr d
  | .equivalentClasses _ cs | .disjointClasses _ cs | .disjointUnion _ _ cs => expressions cs
  | .objectPropertyDomain _ _ c | .objectPropertyRange _ _ c | .dataPropertyDomain _ _ c
  | .hasKey _ c _ _ | .classAssertion _ c _ => expr c
  | .dataPropertyRange _ _ d | .datatypeDefinition _ _ d => range d
  | .dataPropertyAssertion _ _ _ l | .negativeDataPropertyAssertion _ _ _ l => literal l
  | _ => true

theorem axiom_sound : ∀ a, checkAxiom a = true → Scope.axiom (vocab o) a
  | .declaration ..,_ | .annotationAssertion ..,_ | .subAnnotationPropertyOf ..,_
  | .annotationPropertyDomain ..,_ | .annotationPropertyRange ..,_ => True.intro
  | .subClassOf _ c d,h => by
    rw [Scope.axiom]
    obtain ⟨hc,hd⟩ := Bool.and_eq_true_iff.mp h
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

def check (p : Struct.Ontology) : Bool := p.axioms.all checkAxiom

theorem check_congr {p q : Struct.Ontology} (same : ∀ a, a ∈ p.axioms ↔ a ∈ q.axioms) :
    check p = check q := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,List.all_eq_true,same]

theorem sound {p : Struct.Ontology} (ok : check p = true) : StructuralCheck.InScope (vocab o) p :=
  fun a ha => axiom_sound o a (List.all_eq_true.mp ok a ha)

theorem family {r : Mapping.Resolve.Retrieval} {start : WfIri}
    {p : Mapping.Resolve.Result r start} (ok : check p.logical = true) :
    ∀ a, p.family.axiomSet p.root a → Scope.axiom (vocab o) a := by
  rw [← p.logical_eq]
  exact sound o ok

#print axioms literal_sound
#print axioms facet_sound
#print axioms range_sound
#print axioms expr_sound
#print axioms axiom_sound
#print axioms check_congr
#print axioms sound
#print axioms family

end L4Factoidal.OWL.JointScope
