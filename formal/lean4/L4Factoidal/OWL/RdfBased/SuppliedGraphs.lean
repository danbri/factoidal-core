/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.4 and 4.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

An explicit choice of additional premises for those definitions. This
is a parameterised selection policy, independent of interpretation.
It makes no claim about a normative document retrieval algorithm.
Only owl:imports statements in supplied graphs can add premises.
There is no dereferencing of vocabulary IRIs, namespace IRIs, or
statements true only in an interpretation.
-/
import L4Factoidal.OWL.RdfBased.GraphCollections

namespace L4Factoidal.OWL.RdfBased.Rdf2004.SuppliedGraphs
open L4Factoidal.RDF Spec2004
open VocabularyTables (owlImports)

/-- A caller can supply zero, one or several graphs at a document IRI.
These graphs are sets of RDF 2004 statements. -/
abbrev Store := WfIri → Graph2004 → Prop

/-- The subject may be an IRI or blank. Only IRI objects are lookup
keys. Every locally available response to a selected link is included.
A finite path suffices even if the store has cycles or is infinite. -/
inductive Reach (store : Store) (start : Graph2004) : Graph2004 → Prop where
  | root : Reach store start start
  | step {g h : Graph2004} {i : WfIri} {s : Subject} (prev : Reach store start g)
      (edge : g ⟨s,owlImports,.iri i⟩) (supplied : store i h) : Reach store start h

def Closed (store : Store) (gs : Collection) : Prop :=
  ∀ {g h : Graph2004} {i : WfIri} {s : Subject},
    gs g → g ⟨s,owlImports,.iri i⟩ → store i h → gs h

variable {store other : Store} {root g h : Graph2004} {gs : Collection}

theorem closed : Closed store (Reach store root) :=
  fun prev edge supplied => .step prev edge supplied

theorem least (base : gs root) (cl : Closed store gs) (path : Reach store root g) : gs g := by
  induction path with
  | root => exact base
  | step _ edge got ih => exact cl ih edge got

/-- Closure gives the upper bound. The reverse inclusion rules out
unrelated graphs, including entire disconnected cycles. -/
theorem eq_of_closed (base : gs root) (closed : Closed store gs)
    (all : ∀ g, gs g → Reach store root g) : Reach store root = gs :=
  funext fun g => propext ⟨least base closed,all g⟩

/-- A common finite case is a store in which every response is
actually requested. Bounding the entire store suffices for closure. -/
theorem eq_of_all (base : gs root) (bound : ∀ i g, store i g → gs g)
    (all : ∀ g, gs g → Reach store root g) : Reach store root = gs :=
  eq_of_closed base (fun _ _ got => bound _ _ got) all

theorem eq_iff :
    Reach store root = gs ↔ gs root ∧ Closed store gs ∧ ∀ g, gs g → Reach store root g := by
  constructor
  · rintro rfl
    exact ⟨.root,closed,fun _ mem => mem⟩
  · rintro ⟨base,cl,all⟩
    exact eq_of_closed base cl all

theorem Reach.trans (first : Reach store root g) (next : Reach store g h) :
    Reach store root h :=
  least first closed next

/-- Any two members of the same cycle select the same premises. -/
theorem cycle (out : Reach store root g) (back : Reach store g root) :
    Reach store root = Reach store g :=
  eq_of_closed back closed (fun _ path => out.trans path)

/-- If all responses to direct links are the root itself (including
no responses), the selected collection consists of the root alone. -/
theorem singleton_iff :
    Reach store root = (· = root) ↔
      ∀ {i : WfIri} {s : Subject} {g : Graph2004},
        root ⟨s,owlImports,.iri i⟩ → store i g → g = root := by
  constructor
  · intro eq i s g edge supplied
    have mem : Reach store root g := .step .root edge supplied
    rw [eq] at mem
    exact mem
  · intro only
    refine eq_of_closed rfl ?_ ?_
    · rintro _ _ _ _ rfl edge got
      exact only edge got
    · rintro _ rfl
      exact .root

/-- Names in other statements do not select a graph, even when a
document for their namespace is present in the store. -/
theorem no_imports (absent : ∀ s i, ¬ root ⟨s,owlImports,.iri i⟩) :
    Reach store root = (· = root) :=
  singleton_iff.mpr (fun edge _ => (absent _ _ edge).elim)

def Links (g : Graph2004) (i : WfIri) : Prop := ∃ s, g ⟨s,owlImports,.iri i⟩

/-- These IRIs occur as import targets in the selected graphs.
A missing response does not erase the request. -/
def Requested (store : Store) (root : Graph2004) (i : WfIri) : Prop :=
  ∃ g, Reach store root g ∧ Links g i

theorem Requested.includes {i : WfIri} (ask : Requested store root i)
    (got : store i h) : Reach store root h := by
  obtain ⟨_,prev,_,edge⟩ := ask
  exact .step prev edge got

theorem Requested.of_links {i : WfIri} (more : ∀ j, Links g j → Links h j)
    (ask : Requested store g i) : Requested store h i := by
  obtain ⟨x,path,link⟩ := ask
  have transfer : ∀ j, Links x j → Requested store h j := by
    clear link
    induction path with
    | root => exact fun j edge => ⟨h,.root,more j edge⟩
    | step _ edge got ih =>
      exact fun _ last => ⟨_,(ih _ ⟨_,edge⟩).includes got,last⟩
  exact transfer i link

theorem links_rename (g : Graph2004) (f : BNodeId → BNodeId) (i : WfIri) :
    Links (g.rename f) i ↔ Links g i := by
  constructor
  · rintro ⟨s,⟨x,p,o⟩,mem,eq⟩
    have pred : p = owlImports := congrArg Statement.p eq
    have obj := congrArg Statement.o eq
    subst p
    cases o <;> cases obj
    exact ⟨x,mem⟩
  · rintro ⟨s,edge⟩
    exact ⟨_,⟨s,owlImports,.iri i⟩,edge,rfl⟩

/-- The caller may rename blanks in the root before following links.
Even a noninjective substitution preserves the queried document IRIs.
This only concerns requests. Merging blanks can change graph truth. -/
theorem requested_rename (store : Store) (root : Graph2004) (f : BNodeId → BNodeId) :
    Requested store (root.rename f) = Requested store root :=
  funext fun _ => propext
    ⟨Requested.of_links (fun i => (links_rename root f i).mp),
     Requested.of_links (fun i => (links_rename root f i).mpr)⟩

theorem Reach.of_more (path : Reach store root g)
    (more : ∀ i, Requested store root i → ∀ h, store i h → other i h) :
    Reach other root g := by
  induction path with
  | step prev edge got ih => exact .step ih edge (more _ ⟨_,prev,_,edge⟩ _ got)
  | root => exact .root

/-- Agreement is needed only at targets of links in the old
collection. Unrequested names cannot change the selected graphs. -/
theorem agree (same : ∀ i, Requested store root i → ∀ h, store i h ↔ other i h) :
    Reach store root = Reach other root := by
  symm
  refine eq_of_closed .root ?_ ?_
  · exact fun prev edge got => .step prev edge ((same _ ⟨_,prev,_,edge⟩ _).mpr got)
  · exact fun _ path => path.of_more (fun i req h => (same i req h).mp)

/-! ## Optional checks on the supplied responses -/

def Missing (store : Store) (root : Graph2004) (i : WfIri) : Prop :=
  Requested store root i ∧ ¬ ∃ g, store i g

/-- Distinct here means unequal sets of statements in the supplied
scope. Blank-node isomorphism is not used to collapse responses. -/
def Ambiguous (store : Store) (root : Graph2004) (i : WfIri) : Prop :=
  Requested store root i ∧ ∃ g h, store i g ∧ store i h ∧ g ≠ h

def Determinate (store : Store) (root : Graph2004) : Prop :=
  ∀ i, Requested store root i → ∃ g, store i g ∧ ∀ h, store i h → h = g

theorem determinate_iff :
    Determinate store root ↔ (∀ i, ¬ Missing store root i) ∧ ∀ i, ¬ Ambiguous store root i := by
  constructor
  · intro unique
    constructor
    · rintro i ⟨req,absent⟩
      obtain ⟨g,got,_⟩ := unique i req
      exact absent ⟨g,got⟩
    · rintro i ⟨req,g,h,left,right,ne⟩
      obtain ⟨_,_,only⟩ := unique i req
      exact ne ((only g left).trans (only h right).symm)
  · rintro ⟨present,atMostOne⟩ i req
    have available : ∃ g, store i g :=
      Classical.byContradiction fun no => present i ⟨req,no⟩
    obtain ⟨g,got⟩ := available
    exact ⟨g,got,fun h mem =>
      Classical.byContradiction fun ne => atMostOne i ⟨req,h,g,mem,got,ne⟩⟩

/-! ## Effect of additional responses on the premise collection -/

variable {A : Type} {d : Specification A} {multiple : Bool}

theorem entails_more (more : ∀ i g, store i g → other i g)
    (ent : Rdf2004.Entails d multiple (Reach store root) gs) :
    Rdf2004.Entails d multiple (Reach other root) gs :=
  ent.more (fun _ path => path.of_more (fun i _ => more i))

theorem consistent_fewer (more : ∀ i g, store i g → other i g)
    (sat : Rdf2004.Consistent d multiple (Reach other root)) :
    Rdf2004.Consistent d multiple (Reach store root) :=
  sat.fewer (fun _ path => path.of_more (fun i _ => more i))

#print axioms closed
#print axioms least
#print axioms eq_of_closed
#print axioms eq_of_all
#print axioms eq_iff
#print axioms Reach.trans
#print axioms cycle
#print axioms singleton_iff
#print axioms no_imports
#print axioms Requested.includes
#print axioms Requested.of_links
#print axioms links_rename
#print axioms requested_rename
#print axioms Reach.of_more
#print axioms agree
#print axioms determinate_iff
#print axioms entails_more
#print axioms consistent_fewer
end L4Factoidal.OWL.RdfBased.Rdf2004.SuppliedGraphs
