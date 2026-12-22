/-
OWL Semantics and Abstract Syntax (10 February 2004), §4.1,
Transformation Table, dataLiteral, oneOf(v₁ … vₙ) and SEQ.
https://www.w3.org/TR/2004/REC-owl-semantics-20040210/mapping.html#transformation

The literal sequence subproduction only. The caller supplies fresh cell
names in the surrounding translation and chooses the optional list types.
Retain plain and typed 2004 literals until explicitly projecting a graph.
-/
import L4Factoidal.RDF.Spec2004Terms
import L4Factoidal.OWL.MappingSequence
import L4Factoidal.OWL.MappingListReadings

namespace L4Factoidal.OWL.Mapping2004
open L4Factoidal.RDF Spec2004 Mapping

abbrev DataLiteral := Sum Plain Typed
abbrev Cells := List (BNodeId × DataLiteral)

def value : DataLiteral → Object
  | .inl l => .plain l
  | .inr l => .typed l

def head : Cells → Subject
  | [] => .iri rdfNil
  | (x,_) :: _ => .bnode x

private def ref : Subject → Object
  | .bnode b => .bnode b
  | .iri i => .iri i

/-- Item order is significant. Repetition is allowed. The graph of
each sequence is a set of statements in the 2004 abstract syntax. -/
def edges : Cells → Graph2004
  | [] => fun _ => False
  | (x,l) :: xs => fun t =>
      t = ⟨.bnode x,rdfFirst,value l⟩ ∨ t = ⟨.bnode x,rdfRest,ref (head xs)⟩ ∨ edges xs t

def emit (mark : BNodeId → Prop) (xs : Cells) : Graph2004 := fun t =>
  edges xs t ∨ ∃ x ∈ xs.map Prod.fst, mark x ∧ t = ⟨.bnode x,rdfType,.iri rdfList⟩

/-- This part of the transformation leaves the optional choice on
each cell independent. No cell may be used twice. -/
def LiteralSequence (items : List DataLiteral) (main : Subject) (g : Graph2004) : Prop :=
  ∃ (xs : Cells) (mark : BNodeId → Prop), (xs.map Prod.fst).Nodup ∧
    xs.map Prod.snd = items ∧ head xs = main ∧ emit mark xs = g

variable (convert : DataLiteral → WfLiteral)

/-- Only the kind of object matters to Table 5. No identification of
a plain literal with any particular typed literal is needed. -/
private def term : Object → Term
  | .iri i => .iri i
  | .bnode b => .bnode b
  | .plain l => .literal (convert (.inl l))
  | .typed l => .literal (convert (.inr l))

def project (g : Graph2004) : GraphDen :=
  ⟨fun t => ∃ u, g u ∧ t = ⟨u.s,u.p,term convert u.o⟩⟩

private theorem value_term (l : DataLiteral) :
    term convert (value l) = .literal (convert l) := by cases l <;> rfl

private theorem ref_term (s : Subject) : term convert (ref s) = s.toTerm := by cases s <;> rfl

private theorem step (x : BNodeId) (l : DataLiteral) (xs : Cells) :
    project convert (edges ((x,l) :: xs)) =
      {⟨.bnode x,rdfFirst,.literal (convert l)⟩} ∪
      {⟨.bnode x,rdfRest,(head xs).toTerm⟩} ∪ project convert (edges xs) := by
  apply GraphDen.ext
  intro t
  constructor
  · rintro ⟨u,eq | eq | later,rfl⟩
    · subst u; exact .inl (.inl (by rw [value_term]; rfl))
    · subst u; exact .inl (.inr (by rw [ref_term]; rfl))
    · exact .inr ⟨u,later,rfl⟩
  · rintro ((rfl | rfl) | ⟨u,mem,rfl⟩)
    · exact ⟨_,.inl rfl,by rw [value_term]⟩
    · exact ⟨_,.inr (.inl rfl),by rw [ref_term]⟩
    · exact ⟨u,.inr (.inr mem),rfl⟩

theorem footprint (xs : Cells) (distinct : (xs.map Prod.fst).Nodup) :
    ListFootprint (head xs).toTerm
      ⟨xs.map Prod.fst,(xs.map Prod.snd).map (fun l => .literal (convert l))⟩
      (project convert (edges xs)) := by
  induction xs with
  | nil =>
    have empty : project convert (edges []) = ∅ := by
      apply GraphDen.ext
      exact fun _ => ⟨fun ⟨_,h,_⟩ => h,fun h => False.elim h⟩
    rw [empty]
    exact .nil
  | cons pair xs ih =>
    obtain ⟨x,l⟩ := pair
    obtain ⟨fresh,more⟩ := List.nodup_cons.mp distinct
    rw [step]
    exact .cons x _ (ih more) fresh

private theorem slot {x : BNodeId} {xs : Cells} (mem : x ∈ xs.map Prod.fst) :
    ∃ l s, edges xs ⟨.bnode x,rdfFirst,value l⟩ ∧ edges xs ⟨.bnode x,rdfRest,ref s⟩ := by
  induction xs with
  | nil => contradiction
  | cons pair xs ih =>
    obtain ⟨y,l⟩ := pair
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨l,head xs,.inl rfl,.inr (.inl rfl)⟩
    · obtain ⟨a,b,f,r⟩ := ih later
      exact ⟨a,b,.inr (.inr f),.inr (.inr r)⟩

private theorem shape {xs : Cells} {t : Statement} (mem : edges xs t) :
    (t.p = rdfFirst ∧ ∃ l, t.o = value l) ∨ t.p = rdfRest := by
  induction xs with
  | nil => contradiction
  | cons pair xs ih =>
    obtain ⟨x,l⟩ := pair
    rcases mem with rfl | rfl | later
    · exact .inl ⟨rfl,l,rfl⟩
    · exact .inr rfl
    · exact ih later

variable (mark : BNodeId → Prop) (xs : Cells)

/-- All optional markers disappear under the object reading. No
first or rest edge can be removed. -/
theorem anyObject :
    FirstReading.remainder .anyObject (project convert (emit mark xs)) =
      project convert (edges xs) := by
  apply GraphDen.ext
  intro t
  constructor
  · rintro ⟨⟨u,edge | ⟨x,mem,_,rfl⟩,rfl⟩,no⟩
    · exact ⟨u,edge,rfl⟩
    · obtain ⟨l,s,f,r⟩ := slot mem
      exact (no (.inr ⟨rfl,rfl,⟨convert l,_,.inl f,by rw [value_term]; rfl⟩,
        ⟨s,_,.inl r,by rw [ref_term]; rfl⟩⟩)).elim
  · rintro ⟨u,edge,rfl⟩
    have ne : u.p ≠ rdfType := by
      rcases shape edge with ⟨eq,_⟩ | eq <;> rw [eq] <;> decide
    exact ⟨⟨u,.inl edge,rfl⟩,fun h => h.elim (fun a => ne a.1) (fun a => ne a.1)⟩

/-- In the isolated sequence every first object is a literal. Hence
the narrow reading retains all the optional markers. -/
theorem iriOrBlank :
    FirstReading.remainder .iriOrBlank (project convert (emit mark xs)) =
      project convert (emit mark xs) := by
  have noFirst (s : Subject) : ¬ NodeEdge (project convert (emit mark xs)) s rdfFirst := by
    rintro ⟨_,⟨u,hit,rfl⟩,_,hp,node⟩
    change u.p = rdfFirst at hp
    change (term convert u.o).toSubject?.isSome = true at node
    rcases hit with edge | ⟨_,_,_,rfl⟩
    · rcases shape edge with ⟨_,l,eq⟩ | rest
      · rw [eq,value_term] at node
        contradiction
      · exact (by decide : rdfRest ≠ rdfFirst) (rest.symm.trans hp)
    · exact (by decide : rdfType ≠ rdfFirst) hp
  apply GraphDen.ext
  intro t
  refine ⟨fun h => h.1,fun mem => ⟨mem,?_⟩⟩
  obtain ⟨u,edge | ⟨_,_,_,rfl⟩,rfl⟩ := mem
  · intro red
    have ne : u.p ≠ rdfType := by
      rcases shape edge with ⟨eq,_⟩ | eq <;> rw [eq] <;> decide
    exact ne red.1
  · rintro ⟨_,e | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨_,first,_⟩⟩
    · exact (by decide : Term.iri rdfList ≠ .iri owlOntology) e
    · exact (by decide : Term.iri rdfList ≠ .iri rdfsClass) e
    · exact (by decide : Term.iri rdfList ≠ .iri owlClass) e
    · exact (by decide : Term.iri rdfList ≠ .iri rdfProperty) e
    · exact noFirst _ first

/-- The optional markers are the entire difference, including when
a sequence repeats a value or is empty. -/
theorem agree_iff :
    FirstReading.remainder .anyObject (project convert (emit mark xs)) =
      FirstReading.remainder .iriOrBlank (project convert (emit mark xs)) ↔
    ∀ x ∈ xs.map Prod.fst, ¬ mark x := by
  rw [anyObject,iriOrBlank]
  constructor
  · intro eq x mem marked
    have hit : (⟨.bnode x,rdfType,.iri rdfList⟩ : Triple) ∈ project convert (emit mark xs) :=
      ⟨_,.inr ⟨x,mem,marked,rfl⟩,rfl⟩
    rw [← eq] at hit
    obtain ⟨u,h,same⟩ := hit
    have p : rdfType = u.p := congrArg Triple.p same
    rcases shape h with ⟨hp,_⟩ | hp <;> rw [hp] at p <;> revert p <;> decide
  · intro none
    apply GraphDen.ext
    intro t
    constructor
    · rintro ⟨u,h,rfl⟩
      exact ⟨u,.inl h,rfl⟩
    · rintro ⟨u,h | ⟨x,mem,marked,_⟩,eq⟩
      · exact ⟨u,h,eq⟩
      · exact (none x mem marked).elim

/-- Consequently every such SEQ yields a Table 3 pattern with the
same ordered members, for any choice of marker subset. -/
theorem sequence {items main g} (translated : LiteralSequence items main g) :
    Mapping.Sequence main.toTerm (items.map (fun l => .literal (convert l)))
      (FirstReading.remainder .anyObject (project convert g)) := by
  obtain ⟨cs,chosen,distinct,rfl,rfl,rfl⟩ := translated
  rw [anyObject]
  exact ⟨_,footprint convert cs distinct⟩

#print axioms footprint
#print axioms anyObject
#print axioms iriOrBlank
#print axioms agree_iff
#print axioms sequence
end L4Factoidal.OWL.Mapping2004
