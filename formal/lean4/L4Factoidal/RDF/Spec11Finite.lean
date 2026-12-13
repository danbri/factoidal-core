/- Finite presentations of the graphs in RDF.Spec11. -/
import L4Factoidal.RDF.Spec11
import L4Factoidal.RDF.Rdf11Terms

namespace L4Factoidal.RDF.Spec11

theorem term11_iff (t : Term) : Term11 t ↔ t.isRdf11 = true := by
  cases t <;> simp [Term11, Term.isRdf11, Option.isNone_iff_eq_none]

theorem graph11_iff (xs : Graph) :
    (∀ t ∈ GraphDen.ofList xs, Term11 t.o) ↔ xs.isRdf11 = true := by
  simp only [Graph.isRdf11, List.all_eq_true, GraphDen.mem_ofList, term11_iff]

def Graph11.ofList (xs : Graph) (ok : xs.isRdf11 = true) : Graph11 :=
  ⟨.ofList xs, (graph11_iff xs).mpr ok⟩

theorem Graph11.ofList_eq_iff {xs ys : Graph} (hx : xs.isRdf11 = true) (hy : ys.isRdf11 = true) :
    ofList xs hx = ofList ys hy ↔ ∀ t, t ∈ xs ↔ t ∈ ys :=
  ⟨fun h => GraphDen.ofList_eq_iff.mp (congrArg Subtype.val h),
   fun h => Subtype.ext (GraphDen.ofList_eq_iff.mpr h)⟩

#print axioms graph11_iff
#print axioms Graph11.ofList_eq_iff

end L4Factoidal.RDF.Spec11
