/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.2–4.4, Tables 5.1,
5.9 and 5.13. RDF Semantics (2004), §1.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/

A sufficient model certificate. The subjects of one inverse-functional
predicate are blank nodes with a shared literal object. The witness
interprets that predicate by identity, gives every blank the value of
the shared object, and uses the universal relation for the other fresh
predicates. No such choices are required of other interpretations.
-/
import L4Factoidal.OWL.RdfBased.AliasJoint
import L4Factoidal.OWL.RdfBased.ProjectedLiterals
import L4Factoidal.OWL.RdfBased.SharedLiteral

namespace L4Factoidal.OWL.RdfBased.BlankKeyModel
open L4Factoidal.RDF Spec2004 RL VocabularyTables JointDatatypes

private def declaration (q : WfIri) : Triple :=
  ⟨.iri q,rdfType,.iri owlInverseFunctionalProperty⟩

private def keys (xs : List Triple) : List (WfIri × WfLiteral) :=
  xs.filterMap fun t => match t.o with
    | .literal w => some (t.p,w)
    | _ => none

private def blank : Subject → Bool
  | .bnode _ => true
  | .iri _ => false

private def accepts (q : WfIri) (w : WfLiteral) (t : Triple) : Bool :=
  decide (t = declaration q ∨
    (t.p = q ∧ blank t.s = true ∧ t.o = .literal w) ∨
    (t.p ≠ q ∧ Rename.keep t.p = false))

def check (xs : List Triple) : Bool :=
  xs.any (fun t => t.p == rdfType && t.o == .iri owlInverseFunctionalProperty) &&
    AliasProjection.compatible xs && ProjectedLiterals.check xs &&
    (keys xs).any fun (q,w) =>
      !Rename.keep q && decide (declaration q ∈ xs) && SharedLiteral.stable w &&
      xs.all (accepts q w)

variable {xs ys : List Triple}

private theorem key_iff {q : WfIri} {w : WfLiteral} :
    (q,w) ∈ keys xs ↔ ∃ t ∈ xs, t.p = q ∧ t.o = .literal w := by
  rw [keys,List.mem_filterMap]
  apply exists_congr
  rintro ⟨s,p,o⟩
  cases o <;> simp

theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,AliasProjection.compatible_congr same,ProjectedLiterals.check_congr same,
    Bool.and_eq_true,List.any_eq_true,List.all_eq_true,decide_eq_true_eq,Prod.exists,
    key_iff,same]

private def plan (q : WfIri) : Rename.Change :=
  ⟨fun u => if u = q then owlSameAs else owlTopObjectProperty,true⟩

variable {o : Options} {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {multiple : Bool} {i : RDF.Interp} {v : Vocabulary} {l : Assignment i} {p : Parameters i}
    {e : Domain o → i.idom} {g : Graph2004} {pg : g.Projectable}

/-- A literal's denotation is independent of the assignment of blanks.
This lets us choose that very value as the assignment. -/
private theorem independent (a b : BnodeAssignment i.idom) {x : Object}
    {px : x.Projectable} {w : WfLiteral} (eq : x.project px = .literal w) :
    l.object a x = l.object b x := by
  cases x <;> first | rfl | contradiction

private theorem satisfies (sem : Rdf2004.Interpretation (rdf o iri tag r) multiple v l p e)
    (proj : g.project pg = .ofList xs) (cover : v.Covers g)
    {q : WfIri} {w : WfLiteral} (key : (q,w) ∈ keys xs) (stable : SharedLiteral.stable w = true)
    (identity : i.iIri q = i.iIri owlSameAs)
    (other : ∀ u, u ≠ q → Rename.keep u = false → i.iIri u = i.iIri owlTopObjectProperty)
    (verified : xs.all (accepts q w) = true) : Spec2004.Satisfies v l g := by
  obtain ⟨u,mem,_,obj⟩ := key_iff.mp key
  have hit : u ∈ g.project pg := by rw [proj]; exact mem
  obtain ⟨k,mk,eq⟩ := Graph2004.mem_project_iff.mp hit
  have literal : k.o.project (pg _ mk) = .literal w := (congrArg Triple.o eq).trans obj
  let initial : BnodeAssignment i.idom := fun _ => i.idomWit
  let a : BnodeAssignment i.idom := fun _ => l.object initial k.o
  refine ⟨cover,a,?_⟩
  intro t mt
  have mt' : t.project (pg _ mt) ∈ GraphDen.ofList xs := by
    rw [← proj]
    exact Graph2004.mem_project_iff.mpr ⟨t,mt,rfl⟩
  have ok := of_decide_eq_true (List.all_eq_true.mp verified _ mt')
  suffices edge : i.iext (i.iIri t.p) (denotSubject i a t.s) (l.object a t.o) from
    ⟨sem.rdf.properties _ _ _ edge,edge⟩
  rcases ok with decl | ⟨pred,bn,val⟩ | ⟨ne,fresh⟩
  · obtain ⟨s,b,x⟩ := t
    rcases x with _ | _ | ⟨_,_ | _⟩ | _ <;> cases decl
    change icext i (i.iIri q) (i.iIri owlInverseFunctionalProperty)
    rw [identity]
    refine (sem.tables.properties.inverseFunctional _).mpr
      ⟨sem.tables.vocabulary.properties.sameAs.1,?_⟩
    intro x y z xz yz
    exact ((sem.tables.relations.sameAs x z).mp xz).trans
      ((sem.tables.relations.sameAs y z).mp yz).symm
  · change t.p = q at pred
    change blank t.s = true at bn
    rw [pred,identity,sem.tables.relations.sameAs]
    have eq := SharedLiteral.equal sem a (cover k mk).2.2 (cover t mt).2.2 literal
      (show t.o.project (pg _ mt) = .literal w from val) stable
    rw [← eq,independent a initial literal]
    cases hs : t.s <;> rw [hs] at bn <;> first | rfl | contradiction
  · rw [other t.p ne fresh]
    exact sem.tables.vocabulary.properties.topObjectProperty.2 _ _

theorem consistent_valid (pair : Model.Expanded.XmlPair o)
    (admitNames : Model.Expanded.IncludesVocabulary iri)
    (eq : g.project pg = .ofList xs) (valid : g.Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) : Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) := by
  simp only [check,Bool.and_eq_true,List.any_eq_true,Prod.exists,
    Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨_,lex⟩,q,w,key,⟨⟨⟨fresh,_⟩,stable⟩,all⟩⟩ := ok
  let D := rdf o iri tag r
  have read := ProjectedLiterals.readable o iri tag r lex eq
  obtain ⟨p,base⟩ := Model.Expanded.interpretation o pair iri tag r admitNames
    (fun _ => Model.Expanded.nil) g.vocabulary.plain valid.2.1 multiple
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := D)
    (fun _ _ h => ((entry o iri tag r).mp h).1) (plan q)
  have keep : Rename.Stable p (plan q) := by intro h; contradiction
  have model := Rename.interpretation base fix keep fac
  refine Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,model,
    satisfies model eq (ProjectedLiterals.covers valid read) key stable ?_ ?_ all⟩
  · have target : Rename.target (plan q) q = owlSameAs := by simp [Rename.target,plan,fresh]
    exact congrArg (Model.Expanded.name (M := Model.Expanded.family o pair)) target
  · intro u ne free
    have target : Rename.target (plan q) u = owlTopObjectProperty := by
      simp [Rename.target,plan,free,ne]
    exact congrArg (Model.Expanded.name (M := Model.Expanded.family o pair)) target

/-- The premise has a preimage. Every preimage has a model at the
same joint map, even if both RDF 2004 string forms occur together. -/
theorem sound (pair : Model.Expanded.XmlPair o) (r : Reading) (multiple : Bool)
    (ok : check xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      g.Valid D.syntaxRules ∧ Rdf2004.Consistent D multiple (· = g) := by
  have input := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).2
  refine ⟨AliasProjection.exists_compatible input,?_⟩
  intro g pg eq D
  have valid : g.Valid D.syntaxRules := AliasProjection.valid_compatible
    (fun _ h => .inr h) (fun _ h => h) input eq
  exact ⟨valid,consistent_valid pair AliasJoint.vocabulary eq valid ok⟩

#print axioms check_congr
#print axioms consistent_valid
#print axioms sound
end L4Factoidal.OWL.RdfBased.BlankKeyModel
