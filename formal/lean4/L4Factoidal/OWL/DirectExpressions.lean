/-
OWL 2 Direct Semantics §§2.2–2.2.3, Tables 1, 3 and 4.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The two domains are sorts. In a common carrier they are the disjoint
summands of Obj ⊕ Data. A fixed datatype map may be interpreted in
different data domains. Only actual values of its datatypes have to
embed. Additional elements of Data can belong to rdfs:Literal.

The vocabulary bounds the meaning of these total functions. DirectScope
states the conditions on use of vocabulary, literals and arities. All
OWL 2 datatypes are unary. No n-ary vendor extension is assumed.
-/
import L4Factoidal.OWL.DirectData
import L4Factoidal.OWL.DirectSpec

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}

/-- §2.2. The class, property and individual maps are separate even
where two kinds of entity use the same IRI. NAMED may strictly contain
the denotations of the named individuals in the vocabulary. -/
structure Interpretation (v : Vocabulary D) (Obj Data : Type) where
  objNonempty : Nonempty Obj
  defaultData : Data
  embed : V → Data
  injective : ∀ {t u a b}, D.space t a → D.space u b → embed a = embed b → a = b
  cls : WfIri → Obj → Prop
  obj : WfIri → Obj → Obj → Prop
  dp : WfIri → Obj → Data → Prop
  named : WfIri → Obj
  anonymous : String → Obj
  datatype : WfIri → Data → Prop
  isNamed : Obj → Prop
  thing : ∀ x, cls DS.thing x
  nothing : ∀ x, ¬ cls DS.nothing x
  topObject : ∀ x y, obj DS.topObject x y
  bottomObject : ∀ x y, ¬ obj DS.bottomObject x y
  topData : ∀ x y, dp DS.topData x y
  bottomData : ∀ x y, ¬ dp DS.bottomData x y
  literalTop : ∀ y, datatype rdfsLiteral y
  agrees : ∀ t, D.names t → ∀ y, datatype t y ↔ ∃ a, D.space t a ∧ embed a = y
  named_mem : ∀ i, v.individuals (.named i) → isNamed (named i)

private theorem nondirectional (l : WfLiteral) :
    l.val.direction = none ↔ (literalTerm l).1 ≠ rdfDirLangString := by
  obtain ⟨⟨s, dt, tag, dir⟩, hw⟩ := l
  cases dir <;> cases tag <;> simp [literalTerm, literalWf] at hw ⊢
  · exact hw.2
  · decide
  · exact Subtype.ext hw.1

theorem DatatypeMap.value_congr (D : DatatypeMap V) {a b : WfLiteral}
    (h : literalTerm a = literalTerm b) : D.value a = D.value b := by
  have dir : a.val.direction = none ↔ b.val.direction = none := by
    rw [nondirectional, nondirectional, h]
  simp [DatatypeMap.value, dir, h]

namespace Interpretation
variable (I : Interpretation v Obj Data)

def individual : Individual → Obj
  | .named a => I.named a
  | .anon b => I.anonymous b

/-- Table 1. -/
def op : ObjPropExpr → Obj → Obj → Prop
  | .prop p => I.obj p
  | .inverse p => fun x y => I.obj p y x

/-- Outside VLT the arbitrary default has no semantic significance.
On VLT the literal denotes exactly the value specified by the map. -/
def literal (l : WfLiteral) : Data :=
  match D.value l with
  | some a => I.embed a
  | none => I.defaultData

theorem literal_of_value {l : WfLiteral} {a : V} (h : D.value l = some a) :
    I.literal l = I.embed a := by simp [literal, h]

/-- Table 3. A restriction is the intersection of the datatype
extension with every specified facet extension. -/
def facet (dt f : WfIri) (l : WfLiteral) (y : Data) : Prop :=
  ∃ a b, D.value l = some a ∧ D.space dt b ∧ I.embed b = y ∧ D.facet f a b

def range : DataRange → Data → Prop
  | .datatype t, y => I.datatype t y
  | .intersection rs, y => ∀ r ∈ rs, range r y
  | .union rs, y => ∃ r, ∃ _ : r ∈ rs, range r y
  | .complement r, y => ¬ range r y
  | .oneOf ls, y => ∃ l ∈ ls, I.literal l = y
  | .restriction dt fs, y => I.datatype dt y ∧ ∀ p ∈ fs, I.facet dt p.1 p.2 y

/-- Qualifying successors are data values. Multiple lexical forms for
a single value do not increase the cardinality. -/
def dataFillers (x : Obj) (p : WfIri) (r : Option DataRange) (y : Data) : Prop :=
  I.dp p x y ∧ ∀ d ∈ r, I.range d y

/-- Table 4. At most n excludes n+1 distinct values, including when
the set of qualifying successors is infinite. -/
def expr : ClassExpr → Obj → Prop
  | .cls c, x => I.cls c x
  | .intersection cs, x => ∀ c ∈ cs, expr c x
  | .union cs, x => ∃ c, ∃ _ : c ∈ cs, expr c x
  | .complement c, x => ¬ expr c x
  | .oneOf is, x => ∃ a ∈ is, I.individual a = x
  | .someValuesFrom r c, x => ∃ y, I.op r x y ∧ expr c y
  | .allValuesFrom r c, x => ∀ y, I.op r x y → expr c y
  | .hasValue r a, x => I.op r x (I.individual a)
  | .hasSelf r, x => I.op r x x
  | .minCard n r c, x => Direct.AtLeast n (fun y => I.op r x y ∧ ∀ d ∈ c, expr d y)
  | .maxCard n r c, x => ¬ Direct.AtLeast (n+1) (fun y => I.op r x y ∧ ∀ d ∈ c, expr d y)
  | .exactCard n r c, x =>
    let P := fun y => I.op r x y ∧ ∀ d ∈ c, expr d y
    Direct.AtLeast n P ∧ ¬ Direct.AtLeast (n+1) P
  | .dataSomeValuesFrom ps r, x => ∃ p, ps = [p] ∧ ∃ y, I.dp p x y ∧ I.range r y
  | .dataAllValuesFrom ps r, x => ∃ p, ps = [p] ∧ ∀ y, I.dp p x y → I.range r y
  | .dataHasValue p l, x => I.dp p x (I.literal l)
  | .dataMinCard n p r, x => Direct.AtLeast n (I.dataFillers x p r)
  | .dataMaxCard n p r, x => ¬ Direct.AtLeast (n+1) (I.dataFillers x p r)
  | .dataExactCard n p r, x =>
    Direct.AtLeast n (I.dataFillers x p r) ∧ ¬ Direct.AtLeast (n+1) (I.dataFillers x p r)

theorem literal_congr {a b : WfLiteral} (h : literalTerm a = literalTerm b) :
    I.literal a = I.literal b := by simp [literal, D.value_congr h]

theorem facet_congr (dt f : WfIri) {a b : WfLiteral} (h : literalTerm a = literalTerm b) :
    I.facet dt f a = I.facet dt f b := by funext y; simp [facet, D.value_congr h]

#print axioms literal_congr
#print axioms facet_congr

end Interpretation
end L4Factoidal.OWL.DS
