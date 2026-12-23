/-
RDF/XML Syntax Specification (2004), §§7.2.16 and 7.2.26.
https://www.w3.org/TR/2004/REC-rdf-syntax-grammar-20040210/

A deliberately restricted adapter for the existing RDF/XML reader.
An untagged plain literal and an explicitly typed xsd:string have
the same projection. Only recover the former in the absence of any
datatype attribute, inspected throughout the parsed XML document.
XML parsing and the RDF/XML walk remain the syntax implementation.
-/
import L4Factoidal.Syntax.RdfXml
import L4Factoidal.OWL.RdfBased.EqualityPropagationCheck

namespace L4Factoidal.OWL.RdfBased.PlainXmlInput
open L4Factoidal.RDF Spec2004 EqualityPropagationCheck
open L4Factoidal.Syntax.RdfXml (St findRdfAttr parseRdfXmlWith)

/-- Attribute lists at any depth, including the document element. -/
inductive Site (attrs : List XML.Attribute) : XML.Node → Prop
  | here {name children} : Site attrs (.element name attrs children)
  | child {n name as children} : n ∈ children → Site attrs n →
      Site attrs (.element name as children)

/-- A sufficient condition at every element. The suffix test may
also reject unrelated names ending in 'datatype'. A document failing
this check is outside this adapter, regardless of RDF/XML validity. -/
def clean : XML.Node → Bool
  | .element _ attrs cs =>
    attrs.all (fun a => !a.name.endsWith "datatype") && cs.attach.all (fun n => clean n.val)
  | _ => true
termination_by n => sizeOf n
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem n.property
  omega

/-- The parser cannot select a datatype attribute at any such site,
regardless of prefix spelling or namespace rebinding. -/
theorem no_datatype {attrs : List XML.Attribute} {root : XML.Node}
    (ok : clean root = true) (site : Site attrs root) (st : St) :
    findRdfAttr st "datatype" attrs = none := by
  induction site with
  | here =>
    rw [clean] at ok
    have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1
    rw [L4Factoidal.Syntax.RdfXml.findRdfAttr,L4Factoidal.Syntax.RdfXml.findNsAttr_eq_fast,
      L4Factoidal.Syntax.RdfXml.findNsAttrFast]
    have absent (a : XML.Attribute) (hit : a ∈ attrs) : a.name.endsWith "datatype" = false :=
      by simpa using all a hit
    simp [List.find?_eq_none]
    intro a mem hit
    exact (Bool.false_ne_true ((absent a mem).symm.trans hit)).elim
  | @child n name as cs mem _ ih =>
    rw [clean] at ok
    exact ih (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 ⟨n,mem⟩ (List.mem_attach ..))

/-- Only untagged string literals and resources are admitted. -/
private def convert (t : Triple) : Option Statement :=
  match t.o with
  | .iri u => some ⟨t.s,t.p,.iri u⟩
  | .bnode b => some ⟨t.s,t.p,.bnode b⟩
  | .literal l =>
    if l = Literal.string l.val.lexicalForm then
      some ⟨t.s,t.p,.plain ⟨l.val.lexicalForm,none⟩⟩
    else none
  | .tripleTerm .. => none

def decode (xs : List Triple) : List Statement := xs.filterMap convert

private def agrees (xs ys : List Triple) :=
  xs.all (fun t => ys.contains t) && ys.all (fun t => xs.contains t)

/-- Reparse the supplied document with the same retrieval IRI and
literal mode as the catalogue reader. Reject any dropped statement. -/
def accepts (base text : String) (xs : List Triple) : Bool :=
  xs.all (fun t => (convert t).isSome) &&
  match XML.parseXML text with
  | .error _ => false
  | .ok doc => clean doc.root &&
    match parseRdfXmlWith .rdf2004 text (some base) with
    | .error _ => false
    | .ok ts => agrees xs ts

variable {xs ys : List Triple} {base text : String}

theorem decode_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) (s : Statement) :
    s ∈ decode xs ↔ s ∈ decode ys := by
  simp only [decode,List.mem_filterMap,same]

private theorem agrees_iff : agrees xs ys = true ↔ ∀ t, t ∈ xs ↔ t ∈ ys := by
  simp only [agrees,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun h t => ⟨h.1 t,h.2 t⟩,fun h => ⟨fun t => (h t).mp,fun t => (h t).mpr⟩⟩

theorem accepts_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    accepts base text xs = accepts base text ys := by
  have eq (zs : List Triple) : agrees xs zs = agrees ys zs := by
    apply Bool.eq_iff_iff.mpr
    simp only [agrees_iff,same]
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,same,eq]

private theorem converted {t : Triple} {s : Statement} (hit : convert t = some s) :
    s.o.Projectable ∧ s.o.Unambiguous ∧ ∀ pg, s.project pg = t := by
  obtain ⟨x,q,o⟩ := t
  cases o with
  | iri | bnode => cases hit; exact ⟨trivial,trivial,fun _ => rfl⟩
  | tripleTerm => contradiction
  | literal l =>
    by_cases h : l = Literal.string l.val.lexicalForm
    · simp only [convert,if_pos h,Option.some.injEq] at hit
      cases hit
      exact ⟨trivial,trivial,fun _ => congrArg (fun v => Triple.mk x q (.literal v)) h.symm⟩
    · simp only [convert,if_neg h] at hit
      contradiction

/-- This certificate connects one restricted RDF 2004 reading to the
parsed graph. Other preimages of the same projection may still exist. -/
structure Faithful (base text : String) (xs : List Triple) : Prop where
  tree : ∃ doc, XML.parseXML text = .ok doc ∧
    ∀ attrs, Site attrs doc.root → ∀ st, findRdfAttr st "datatype" attrs = none
  parsed : ∃ ts, parseRdfXmlWith .rdf2004 text (some base) = .ok ts ∧
    GraphDen.ofList ts = .ofList xs
  projectable : (graph (decode xs)).Projectable
  unambiguous : (graph (decode xs)).Unambiguous
  projection : (graph (decode xs)).project projectable = .ofList xs

theorem sound (ok : accepts base text xs = true) : Faithful base text xs := by
  obtain ⟨total,read⟩ := Bool.and_eq_true_iff.mp ok
  split at read
  · contradiction
  rename_i doc xml
  obtain ⟨plain,parsed⟩ := Bool.and_eq_true_iff.mp read
  split at parsed
  · contradiction
  rename_i ts eq
  have same := agrees_iff.mp parsed
  have cert (s : Statement) (mem : graph (decode xs) s) :
      s.o.Projectable ∧ s.o.Unambiguous ∧ ∀ pg, s.project pg ∈ xs := by
    obtain ⟨t,ht,hit⟩ := List.mem_filterMap.mp mem
    obtain ⟨a,b,c⟩ := converted hit
    exact ⟨a,b,fun pg => (c pg).symm ▸ ht⟩
  refine ⟨⟨doc,xml,fun _ site => no_datatype plain site⟩,
    ⟨ts,eq,GraphDen.ext (fun t => (same t).symm)⟩,
    fun t mem => (cert t mem).1,fun t mem => (cert t mem).2.1,?_⟩
  apply GraphDen.ext
  intro t
  constructor
  · rintro ⟨s,mem,rfl⟩
    exact (cert s mem).2.2 _
  · intro mem
    obtain ⟨s,hit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp total t mem)
    exact ⟨s,List.mem_filterMap.mpr ⟨t,mem,hit⟩,(converted hit).2.2 _⟩

theorem Faithful.unique (ok : Faithful base text xs)
    {g : Graph2004} (pg : g.Projectable) (ug : g.Unambiguous)
    (proj : g.project pg = .ofList xs) : g = graph (decode xs) :=
  Graph2004.project_injective pg ok.projectable ug ok.unambiguous (proj.trans ok.projection.symm)

theorem contains_plain (ok : accepts base text xs = true)
    (hit : xs.any (fun t => t.o.toSubject?.isNone) = true) :
    ∃ s, (graph (decode xs)).vocabulary.plain ⟨s,none⟩ := by
  obtain ⟨t,ht,nonresource⟩ := List.any_eq_true.mp hit
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨s,found⟩ := Option.isSome_iff_exists.mp (all t ht)
  have mem : graph (decode xs) s := List.mem_filterMap.mpr ⟨t,ht,found⟩
  obtain ⟨x,q,obj⟩ := t
  cases obj with
  | iri | bnode | tripleTerm => contradiction
  | literal l =>
    simp only [convert] at found
    split at found
    · cases found
      exact ⟨l.val.lexicalForm,_,mem,rfl⟩
    contradiction

#print axioms contains_plain
#print axioms no_datatype
#print axioms accepts_congr
#print axioms decode_congr
#print axioms sound
#print axioms Faithful.unique
end L4Factoidal.OWL.RdfBased.PlainXmlInput
