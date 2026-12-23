/-
Sufficient CP 6 checks for standalone data enumerations. The input to
the mapping client is a pair of RDF graphs. Syntax and retrieval are
explicit premises of the document judgement. A declined check leaves
the classification and the semantic answer open.
-/
import L4Factoidal.OWL.DataEnumerationDL
import L4Factoidal.OWL.MappingFirstTasks
import L4Factoidal.OWL.MappingFirstEvidence

namespace L4Factoidal.OWL
open L4Factoidal.RDF Struct Struct.Structural Struct.DL
open Conformance RdfBased.JointDatatypes

namespace DataEnumerationDL

private def ordinary (i : WfIri) : Bool :=
  [Profiles.nsRdf, Profiles.nsRdfs, Profiles.nsXsd, Profiles.nsOwl].all
    fun n => !i.val.startsWith n

private theorem fresh {i : WfIri} (ok : ordinary i = true) : ¬ Reserved i := by
  rintro ⟨n,hn,t,eq⟩
  have neg := List.all_eq_true.mp ok n hn
  have pos : i.val.startsWith n = true := by
    rw [String.startsWith_string_iff,eq,String.toList_append]
    exact ⟨t.toList,rfl⟩
  simp [pos] at neg

private def declared (xs : List Axiom) (p : WfIri) : Bool :=
  xs.any fun
    | .declaration [] .dataProperty i => p == i
    | _ => false

private def property (xs : List Axiom) (p : WfIri) : Bool :=
  ordinary p && declared xs p &&
    decide (p ≠ DS.topData ∧ ¬ Builtin .objectProperty p ∧ ¬ Builtin .annotationProperty p)

private theorem property_sound {xs p} (ok : property xs p = true) :
    Property (images axiomId xs) p := by
  simp only [property,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨fresh ok.1.1,?_,ok.2.1,ok.2.2.1,ok.2.2.2⟩
  obtain ⟨a,mem,hit⟩ := List.any_eq_true.mp ok.1.2
  split at hit
  · obtain rfl := beq_iff_eq.mp hit
    exact .inr ⟨_,_,mem,rfl⟩
  · contradiction

private def datatype (l : WfLiteral) : Bool := decide (StandardDatatype (literalId l).1.1)

private def row (xs : List Axiom) : Axiom → Bool
  | .declaration [] .dataProperty p => property xs p
  | .declaration [] .namedIndividual i => ordinary i
  | .classAssertion [] (.cls c) (.named i) => decide (Builtin .cls c) && ordinary i
  | .classAssertion [] (.dataMinCard _ p none) (.named i) => property xs p && ordinary i
  | .classAssertion [] (.dataAllValuesFrom [p] (.oneOf ls)) (.named i) =>
    property xs p && ordinary i && !ls.isEmpty && ls.all datatype
  | .dataPropertyRange [] p (.oneOf ls) => property xs p && !ls.isEmpty && ls.all datatype
  | .dataPropertyAssertion [] p (.named i) l => property xs p && ordinary i && datatype l
  | _ => false

private theorem row_sound {xs a} (ok : row xs a = true) : Row (images axiomId xs) a := by
  unfold row at ok
  split at ok <;> try simp only [Bool.and_eq_true,decide_eq_true_eq,datatype,List.all_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff] at ok
  · exact .prop (property_sound ok)
  · exact .individual (fresh ok)
  · exact .member ok.1 (fresh ok.2)
  · exact .minCard (property_sound ok.1) (fresh ok.2)
  · exact .allValues (property_sound ok.1.1.1) (fresh ok.1.1.2) ok.1.2 ok.2
  · exact .range (property_sound ok.1.1) ok.1.2 ok.2
  · exact .assertion (property_sound ok.1.1) (fresh ok.1.2) ok.2
  · contradiction

/-- Unnamed, unannotated source with no imports. Logical scope is
tested independently of entity typing and structural multiplicity. -/
def check (o : Ontology) : Bool :=
  o.iri.isNone && o.versionIri.isNone && o.imports.isEmpty && o.annotations.isEmpty &&
    o.axioms.all (row o.axioms) && JointScope.check o

theorem check_congr {o q : Ontology} (iri : o.iri = q.iri) (version : o.versionIri = q.versionIri)
    (imports : ∀ i, i ∈ o.imports ↔ i ∈ q.imports)
    (annotations : ∀ a, a ∈ o.annotations ↔ a ∈ q.annotations)
    (same : ∀ a, a ∈ o.axioms ↔ a ∈ q.axioms) : check o = check q := by
  have decl : declared o.axioms = declared q.axioms := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [declared,List.any_eq_true,same]
  have rows : row o.axioms = row q.axioms := by
    funext a
    simp only [row,property,decl]
  apply Bool.eq_iff_iff.mpr
  simp only [check,iri,version,Bool.and_eq_true,List.isEmpty_iff,List.eq_nil_iff_forall_not_mem,
    imports,annotations,List.all_eq_true,rows,same,JointScope.check_congr same]

theorem check_sound {o : Ontology} (ok : check o = true) (opt : Options) :
    (∀ i, ¬ o.written.imports i) ∧ SourceConditions (direct opt) o.written ∧
      ClosureConditions (image axiomId o.written.axioms) := by
  simp only [check,Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨iri,version⟩,imports⟩,annotations⟩,rows⟩,scope⟩ := ok
  have h : Rows o.written.axioms := fun a ha => row_sound (List.all_eq_true.mp rows a ha)
  refine ⟨?_,h.source ?_ ?_ (JointScope.sound opt scope),h.closure⟩
  · simp [Ontology.written,imports]
  · simp [Header,OntologyDen.validHeader,Ontology.written,iri,version]
  · simp [Ontology.written,annotations]

#print axioms check_congr
#print axioms check_sound
end DataEnumerationDL

namespace Mapping.FirstCheck

/-- The source, its imports closure, and the source of the axiom set
given to the semantic proofs must be the same. -/
def StandaloneDL (r : FirstReading) (xs : List Triple) (o : Ontology) : Prop :=
  ∀ {Id : Type} (d : RdfInput Id) (root : Id),
    d.fetch d.start = some (.ofList xs) → d.resolve d.start = some root →
    ∀ opt : Options, r.AdmitsSource d (direct opt) o.written

theorem standaloneDL {r : FirstReading} {xs : List Triple} {o : Ontology}
    (safe : eligible xs = true) (mapped : read r xs = some o)
    (checked : DataEnumerationDL.check o = true) : StandaloneDL r xs o := by
  intro Id d root found resolved opt
  obtain ⟨empty,source,closure⟩ := DataEnumerationDL.check_sound checked opt
  refine FirstReading.admitsSource_of_reads ?_ empty ?_ source closure
  · have none := (eligible_iff.mp safe).2
    rw [FirstReading.reads_no_imports r found resolved (fun _ _ mem => none _ mem rfl)]
    have decl : ofDeclarations [] = fun _ _ => False := by
      funext k i
      simp [ofDeclarations]
    rw [← decl]
    exact read_sound mapped d.fetch
  · funext u
    exact propext ((standard opt u).trans (RdfBased.DirectMap.standard_iff u).symm)

/-- Check each original graph independently under the same reading and
map. No declaration is borrowed from the other graph. -/
def numericPairDL (r : FirstReading) (xs ys : List Triple) : Bool :=
  eligible xs && eligible ys && (read r xs).any fun p => (read r ys).any fun q =>
    DataEnumerationDL.check p && DataEnumerationDL.check q &&
    NumericWitness.check p.axioms && EnumerationOverlapCheck.check p.axioms q.axioms

theorem numericPairDL_congr (r : FirstReading) {xs ys us vs : List Triple}
    (p : GraphDen.ofList xs = .ofList us) (q : GraphDen.ofList ys = .ofList vs) :
    numericPairDL r xs ys = numericPairDL r us vs := by
  have ep : eligible xs = eligible us := by rw [Bool.eq_iff_iff,eligible_iff,eligible_iff,p]
  have eq : eligible ys = eligible vs := by rw [Bool.eq_iff_iff,eligible_iff,eligible_iff,q]
  rw [numericPairDL,numericPairDL,ep,eq,read_congr r p,read_congr r q]

private theorem numericPairDL_scoped {r : FirstReading} {xs ys : List Triple}
    (ok : numericPairDL r xs ys = true) :
    ∃ p q : Ontology, StandaloneDL r xs p ∧ StandaloneDL r ys q ∧
      ∀ opt : Options,
        StructuralCheck.InScope (JointScope.vocab opt) p ∧
        StructuralCheck.InScope (JointScope.vocab opt) q ∧
        Task.ValidReading (JointScope.vocab opt) .consistency (inputs p q) ∧
        Task.ValidReading (JointScope.vocab opt) .positive (inputs p q) := by
  simp only [numericPairDL,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨⟨ep,eq⟩,p,mp,q,mq,⟨⟨dp,dq⟩,sat⟩,ent⟩ := ok
  refine ⟨p,q,standaloneDL ep mp dp,standaloneDL eq mq dq,fun opt => ?_⟩
  have model := NumericWitness.sound (JointScope.vocab opt) (numeric opt) sat
  exact ⟨JointScope.sound opt (Bool.and_eq_true_iff.mp dp).2,
    JointScope.sound opt (Bool.and_eq_true_iff.mp dq).2,
    model,(Task.positive_iff _ _).mpr ⟨model,EnumerationOverlapCheck.sound _ (numeric opt) ent⟩⟩

theorem numericPairDL_sound {r : FirstReading} {xs ys : List Triple}
    (ok : numericPairDL r xs ys = true) :
    ∃ p q : Ontology, StandaloneDL r xs p ∧ StandaloneDL r ys q ∧
      ∀ opt : Options,
        Task.ValidReading (JointScope.vocab opt) .consistency (inputs p q) ∧
        Task.ValidReading (JointScope.vocab opt) .positive (inputs p q) := by
  obtain ⟨p,q,hp,hq,valid⟩ := numericPairDL_scoped ok
  exact ⟨p,q,hp,hq,fun opt => (valid opt).2.2⟩

open Profiles.Identification

/-- The external syntax, graph and retrieval facts needed to apply
a standalone certificate to an RDF/XML input. -/
def Supplied {Id : Type} (d : RdfInput Id) (xs : List Triple) : Prop :=
  d.xml ∧ d.fetch d.start = some (.ofList xs) ∧ ∃ root, d.resolve d.start = some root

theorem StandaloneDL.input {r : FirstReading} {xs : List Triple} {o : Ontology}
    (h : StandaloneDL r xs o) {Id : Type} {d : RdfInput Id} (given : Supplied d xs)
    {opt : Options} (scope : StructuralCheck.InScope (JointScope.vocab opt) o) :
    r.DLInput d (JointScope.vocab opt) o.written.axioms := by
  obtain ⟨syntaxOk,graph,root,resolved⟩ := given
  exact (h d root graph resolved opt).input syntaxOk scope

/-- Both results concern the same premise, and the positive answer
uses precisely the supplied conclusion. Each document has its own
resolution context. No assumption on a non-conclusion is needed. -/
theorem numericPairDL_tasks {r : FirstReading} {xs ys : List Triple}
    (ok : numericPairDL r xs ys = true) {I : Purpose → Type}
    (docs : ∀ role, RdfInput (I role)) (left : Supplied (docs .premise) xs)
    (right : Supplied (docs .conclusion) ys) :
    ∃ input, ∀ opt : Options,
      r.DLTask (JointScope.vocab opt) .consistency docs input ∧
      r.DLTask (JointScope.vocab opt) .positive docs input := by
  obtain ⟨p,q,hp,hq,valid⟩ := numericPairDL_scoped ok
  refine ⟨inputs p q,fun opt => ?_⟩
  obtain ⟨sp,sq,sat,ent⟩ := valid opt
  have prem := hp.input left sp
  have goal := hq.input right sq
  refine ⟨⟨?_,sat⟩,⟨?_,ent⟩⟩
  · intro role used
    simp only [Task.uses,Task.goal,reduceCtorEq,or_false] at used
    subst role
    exact prem
  · intro role used
    simp only [Task.uses,Task.goal,Option.some.injEq] at used
    rcases used with rfl | rfl
    · exact prem
    · exact goal

#print axioms StandaloneDL.input
#print axioms numericPairDL_tasks

#print axioms standaloneDL
#print axioms numericPairDL_congr
#print axioms numericPairDL_sound
end Mapping.FirstCheck
end L4Factoidal.OWL
