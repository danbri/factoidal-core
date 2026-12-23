/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.4–4.5 and Table 5.14.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Negative_Entailment_Tests

The countermodel and the consistency witness for the non-conclusion
share a datatype map, reading and tuple option. The assignments of
individual names may differ between these two interpretations.
-/
import L4Factoidal.OWL.RdfBased.ScopedKeyCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.AllValuesCarrier
import L4Factoidal.OWL.RdfBased.Model.Expanded.AllValuesBasis
import L4Factoidal.OWL.RdfBased.ClassListConsistency
import L4Factoidal.OWL.RdfBased.TestInputs

namespace L4Factoidal.OWL.RdfBased.ScopedKeyCheck
open L4Factoidal.RDF Spec2004 RL JointDatatypes Model.Expanded
open AliasSearch (Plan)

section
variable {M : Family} (lit : WfLiteral → U M)
local notation "J" => AllValues.interp lit

theorem facts_hold (a : BnodeAssignment (U M)) : GraphDen.HoldsAll J a (.ofList facts) := by
  intro t hit
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ClassList.isClass lit 8
  · exact ClassList.isClass lit 8
  · exact (prop_edge lit 19 (cls 8) (cls 7)).mpr
      ((key_link _ _).mpr (.inl ⟨.inr (.inr rfl),.inr (.inr rfl)⟩))
  · exact ClassList.prop_first lit _ (.inr rfl)
  · exact ClassList.prop_rest_tail lit
  · exact ClassList.universal lit (cls 7)
  · exact ClassList.isProperty lit 13
  · exact (classOf lit 8 Model.Expanded.nil).mpr
      (by change (Model.ext 8).testBit 45 = true; decide +kernel)
  · exact ClassList.universal lit Model.Expanded.nil
  · exact ClassList.universal lit Model.Expanded.nil
  · exact ClassList.universal lit (cls 4)
  · exact ((ClassList.relations lit).sameAs _ _).mpr rfl

/-- Both endpoints are named. No choice of assignment to conclusion
blank nodes can make this edge true. -/
private theorem omitted (p : Plan) (l : Assignment J) (a : BnodeAssignment (U M))
    (t : Statement) (pt : t.o.Projectable) (bad : separated p (t.project pt) = true) :
    ¬ Holds (Rename.assign l p.change) a t := by
  rcases t with ⟨s,q,v⟩
  cases s with
  | bnode => contradiction
  | iri x =>
    cases v with
    | bnode | typed => contradiction
    | plain s => obtain ⟨_,_ | _⟩ := s <;> contradiction
    | iri y =>
      simp only [Statement.project,Object.project,separated,Bool.and_eq_true,
        Bool.or_eq_true,beq_iff_eq] at bad
      obtain ⟨rfl,apart⟩ := bad
      rintro ⟨_,hit⟩
      change (J).iext ((J).iIri (Rename.target p.change owlSameAs))
        ((J).iIri (Rename.target p.change x)) ((J).iIri (Rename.target p.change y)) at hit
      rw [Rename.fixed_target _ (by decide +kernel : Rename.protectedName owlSameAs = true)] at hit
      have eq := ((ClassList.relations lit).sameAs _ _).mp hit
      rcases apart with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · rw [hx,hy] at eq
        exact ClassList.clsNotNil 4 eq.symm
      · rw [hx,hy] at eq
        exact ClassList.clsNotNil 4 eq
end

variable {o : Options} {r : Reading} {multiple : Bool} {xs ys : List Triple}
local notation "D₀" => rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r

private theorem witness (pair : XmlPair o) {g : Graph2004} {pg : g.Projectable}
    (eq : g.project pg = .ofList xs) (p : Plan) (ok : accepts p xs = true) :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ params embed,
      Rdf2004.Satisfies D₀ multiple v l params embed g ∧
      ∀ (a : BnodeAssignment i.idom) (t : Statement) (pt : t.o.Projectable),
        separated p (t.project pt) = true → ¬ Holds l a t := by
  obtain ⟨safe,verified⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨compatible,lex⟩ := Bool.and_eq_true_iff.mp safe
  have valid : g.Valid (D₀).syntaxRules := AliasProjection.valid_compatible
    (fun _ h => .inr h) (fun _ h => h) compatible eq
  have read := ProjectedLiterals.readable o AliasJoint.admitted
    (fun t => AliasProjection.language t = true) r lex eq
  let b := AllValues.basis o pair AliasJoint.admitted (fun t => AliasProjection.language t = true)
    r AliasJoint.vocabulary (fun _ => Model.Expanded.nil) g.vocabulary.plain valid.2.1
  have base := AllValues.interpretation _ b multiple
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := D₀)
    (fun _ _ h => ((entry o AliasJoint.admitted (fun t => AliasProjection.language t = true) r).mp h).1) p.change
  have model := Rename.interpretation base fix (BasisAssignment.stable b fac) fac
  let i := AllValues.interp (M := family o pair) (fun _ => Model.Expanded.nil)
  let a := AliasSearch.blanks i p
  let l := Model.assignment (i := i) D₀ (realise o pair)
  refine ⟨_,_,_,_,_,⟨model,ProjectedLiterals.covers valid read,a,?_⟩,omitted _ p l⟩
  intro t ht
  have edge := KeyListCheck.edges base.tables.vocabulary.properties.topObjectProperty.2
    (facts_hold _ a) verified eq l t ht
  exact ⟨model.rdf.properties _ _ _ edge,edge⟩

/-- W3C negative test obligations for every RDF 2004 preimage, with
existence on both sides. A failed candidate gives no semantic verdict. -/
theorem counter_sound (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (ok : counter xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      Rdf2004.ValidReading (rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r)
        multiple .negative (· = g) (· = h) := by
  simp only [counter,Bool.and_eq_true,List.any_eq_true] at ok
  obtain ⟨⟨⟨_,source⟩,t,mem,bad⟩,goal⟩ := ok
  have existsOf {p : Plan} {us : List Triple} (h : accepts p us = true) :=
    AliasProjection.exists_compatible (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  refine ⟨existsOf source,existsOf goal,?_⟩
  intro g pg eq h ph out
  obtain ⟨_,_,_,_,_,satGoal,_⟩ := witness (r := r) (multiple := multiple) pair out together goal
  obtain ⟨v,i,l,p,e,sat,omitEdge⟩ := witness (r := r) (multiple := multiple) pair eq (plan xs) source
  refine Rdf2004.valid_negative_iff.mpr
    ⟨?_,Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,satGoal⟩⟩
  intro ent
  obtain ⟨_,a,holds⟩ := ent v i l p e sat.1 (by rintro _ rfl; exact sat.2) h rfl
  have hit : t ∈ h.project ph := by rw [out]; exact mem
  obtain ⟨u,hu,rfl⟩ := Graph2004.mem_project_iff.mp hit
  exact omitEdge a u (ph _ hu) bad (holds _ hu)

#print axioms facts_hold
#print axioms omitted
#print axioms witness
#print axioms counter_sound
end L4Factoidal.OWL.RdfBased.ScopedKeyCheck
