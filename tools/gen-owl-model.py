#!/usr/bin/env python3
"""Reproduce the finite proposal in OWL/RdfBased/Model/Matrix.lean.

Run from the repository root with Python 3.9 or newer.

    python3 tools/gen-owl-model.py | diff - formal/lean4/L4Factoidal/OWL/RdfBased/Model/Matrix.lean

This offline calculation takes no ontology input. It proposes constants for
one example. No build or proof runs it. Model/Tables.lean checks the actual
infinite interpretation against the independent semantic predicates.
"""
from itertools import product

pred = ("type domain range subp subc eqp eqc disP disC inv comp same diff all data "
        "restrictionLink disUnion uniqueData chain key src target val ass empty "
        "first rest listInter listUnion listDisUnion listMembers selfPair repeatRest selfLink "
        "leftData middleData").split()
# The internal key List names the singleton {nil}. rdf:List is interpreted as Thing.
kinds = "IC IP LV IDC Thing Empty DP Kind List F IF S A R I T N X U Real".split()
# The eleven additional properties occupy the fixed points 55–65.
# Property masks use the dense index. Pairs in a mask use points.
points = [*range(25), *range(55, 66)]
assert len(pred) == len(points) == 36 and len(kinds) == 20
ix = dict(zip(pred, points)) | dict(zip(kinds, range(25, 45)))


def atoms(*names):
    return {ix[name] for name in names}


def pairs(xs, ys):
    return set(product(xs, ys))


width = 69
IR = set(range(width))
IP = set(points)
cells = set(range(34, 40))  # nonempty lists of repeated owl:Thing
singleton = ix["T"]  # a one-element list containing owl:Nothing
mixed = ix["IDC"]  # owl:Thing followed by owl:Nothing
props = {31, 32}  # one or two copies of owl:topObjectProperty
individuals = {25, 26, 27}  # one to three copies of rdf:nil
# A four-entry list ends with the existing singleton [nil] at 27.
# Its first three cells denote Thing, Nothing and the singleton class.
distinct = {29: 30, 30: 26, 33: 29}
key_cell = 42  # singleton list of the inverse-functional data property
# A ternary list of disjoint classes ends at the existing [Empty].
# Only its two-entry suffix has a class representing its union.
class_triple, class_pair = 43, 44
# Pairwise disjoint roles. The two longer paths cannot reach selfPair
# through type, since nil is not a class. The suffix [selfPair] is
# inverse functional, so all three readings are keys for every class.
role_triple, role_pair, role_last = 55, 56, 57
role_cells = {role_triple, role_pair, role_last}
# These two extra data properties and uniqueData have disjoint sources.
# The last cell is the existing singleton. Both longer chains are empty.
data_triple, data_pair = 58, 59
data_cells = {data_triple, data_pair}
IC = set(range(25, 45))
LV = set(range(46, 55))
nil = 45
I2, P2, C2 = pairs(IR, IR), pairs(IP, IP), pairs(IC, IC)
diagonal = {(x, x) for x in IR}
initial = {
    "IC": IC, "IP": IP, "LV": LV, "IDC": atoms("LV", "N", "X", "U", "Real"),
    "Thing": IR, "Empty": set(), "DP": atoms("data", "empty", "uniqueData", "leftData", "middleData"),
    "Kind": atoms("empty"), "List": {nil}, "N": {46, 47, 48},
    "X": {49, 50, 51}, "U": {52, 53, 54}, "Real": {46, 47, 48},
}


def source(edges):
    return {x for x, y in edges}


def target(edges):
    return {y for x, y in edges}


def rev(edges):
    return {(y, x) for x, y in edges}


def transitive(edges):
    rows = {}
    for x, y in edges:
        rows.setdefault(x, set()).add(y)
    return all((x, z) in edges for x, y in edges for z in rows.get(y, ()))


characteristics = {
    "F": lambda r: len(r) == len(source(r)),
    "IF": lambda r: len(r) == len(target(r)),
    "S": lambda r: r == rev(r),
    "A": lambda r: r.isdisjoint(rev(r)),
    "R": lambda r: diagonal <= r,
    "I": lambda r: diagonal.isdisjoint(r),
    "T": transitive,
}


def links(extra):
    # No fixed row has all three links of a negative assertion. Only the
    # four properties below can gain edges in the infinite construction.
    return {
        "src": pairs({25, 55, 56, 58} | extra, IR) | {(60, 55)},
        "target": pairs({25, 55, 57, 59} | extra, IR) | {(60, 55)},
        "ass": pairs({56, 57} | extra, IP) | {(26, 56)},
        "val": pairs({25, 58, 59} | extra, LV),
    }


def update(e, c):
    """Simultaneously recompute the dependent rows and class extensions."""
    members = initial.copy()
    for name, test in characteristics.items():
        members[name] = {p for p in IP if test(e[p])}
    pc = pairs(IP, IC)
    edges = {
        "type": {(x, a) for a in IC for x in c[a]},
        "domain": {(p, a) for p, a in pc if source(e[p]) <= c[a]},
        "range": {(p, a) for p, a in pc if target(e[p]) <= c[a]},
        "subp": {(p, q) for p, q in P2 if e[p] <= e[q]},
        "subc": {(a, b) for a, b in C2 if c[a] <= c[b]},
        "eqp": {(p, q) for p, q in P2 if e[p] == e[q]},
        "eqc": {(a, b) for a, b in C2 if c[a] == c[b]},
        "disP": {(p, q) for p, q in P2 if e[p].isdisjoint(e[q])},
        "disC": {(a, b) for a, b in C2 if c[a].isdisjoint(c[b])},
        "inv": {(p, q) for p, q in P2 if e[p] == rev(e[q])},
        "comp": {(a, b) for a, b in C2 if c[a] == IR - c[b]},
        "same": diagonal, "diff": I2 - diagonal, "all": I2, "data": pairs(IR, LV),
        # Table 5.10 needs a witness for the empty sequence. The
        # intersection link already relates Thing to nil. This leaves
        # a separate class-to-property relation for a restriction.
        "restrictionLink": pairs(atoms("Thing"), atoms("all")),
        "disUnion": pairs(atoms("Empty"), {nil}) | pairs(atoms("List"), individuals),
        "uniqueData": pairs({nil}, LV),
        "leftData": pairs({singleton}, LV),
        "middleData": pairs({key_cell}, LV),
        "chain": {(p, nil) for p in IP if diagonal <= e[p]} | pairs(atoms("all"), props)
                 | {(p, key_cell) for p in IP if e[ix["uniqueData"]] <= e[p]}
                 | pairs(IP, {role_triple, role_pair} | data_cells)
                 | {(p, role_last) for p in IP if e[ix["selfPair"]] <= e[p]},
        "key": pairs({a for a in IC if len(c[a]) <= 1}, props | {nil}) | pairs(IC, {key_cell} | role_cells | data_cells),
        "empty": set(),
        "first": pairs(cells | {mixed}, atoms("Thing")) | {(singleton, 30)}
                 | pairs(props, atoms("all")) | pairs(individuals, {nil}) | set(distinct.items())
                 | {(key_cell, ix["uniqueData"]), (class_triple, ix["IC"]), (class_pair, ix["IP"])}
                 | {(data_triple, ix["leftData"]), (data_pair, ix["middleData"])}
                 | {(role_triple, ix["uniqueData"]), (role_pair, ix["type"]), (role_last, ix["selfPair"])},
        "rest": {(i, i + 1) for i in cells if i < 39} | {(39, nil), (singleton, nil)}
                | {(mixed, singleton), (31, 32), (32, nil), (25, 26), (26, 27), (27, nil)}
                | {(29, 30), (30, 33), (33, 27), (key_cell, nil)}
                | {(class_triple, class_pair), (class_pair, singleton)}
                | {(data_triple, data_pair), (data_pair, key_cell)}
                | {(role_triple, role_pair), (role_pair, role_last), (role_last, nil)},
        "listInter": pairs(atoms("Thing"), cells | {nil}) | pairs({30}, {singleton, mixed, class_triple, class_pair}),
        "listUnion": pairs(atoms("Thing"), cells | {mixed}) | {(30, nil), (30, singleton), (ix["IP"], class_pair)},
        "listDisUnion": {(30, nil), (29, 39), (30, singleton), (29, mixed), (ix["IP"], class_pair)},
        "listMembers": pairs({29}, {nil, 39, singleton, mixed, class_triple, class_pair}) | {(24, nil), (24, 32), (nil, 27)}
                       | pairs({nil}, distinct) | pairs({24}, {key_cell} | role_cells | data_cells),
        # A separate interpretation can name these three properties.
        # Repeating a cell is compatible with the finite list reading.
        "selfPair": {(nil, nil)},
        "repeatRest": {(25, 25), (25, 26), (26, 27), (27, nil)},
        "selfLink": {(ix["List"], ix["selfPair"])},
        **links(set()),
    }
    return ({ix[n]: v for n, v in edges.items()}, {ix[n]: v for n, v in members.items()})


def find():
    # No general convergence claim. These particular sets stabilise in five steps.
    state = ({p: set() for p in IP}, {a: set() for a in IC})
    for _ in range(5):
        state = update(*state)
    assert update(*state) == state
    return state


def mask(bits):
    return sum(1 << k for k in bits)


def matrix(edges):
    return mask(width * x + y for x, y in edges)


property_labels = [
    'rdf:type', 'rdfs:domain', 'rdfs:range', 'rdfs:subPropertyOf', 'rdfs:subClassOf',
    'owl:equivalentProperty', 'owl:equivalentClass', 'owl:propertyDisjointWith',
    'owl:disjointWith', 'owl:inverseOf', 'owl:complementOf', 'owl:sameAs',
    'owl:differentFrom', 'owl:topObjectProperty', 'owl:topDataProperty',
    'class-to-property witness',
    'owl:disjointUnionOf, owl:unionOf and owl:oneOf', 'Inverse-functional data property',
    'owl:propertyChainAxiom', 'owl:hasKey', 'owl:sourceIndividual',
    'owl:targetIndividual', 'owl:targetValue', 'owl:assertionProperty',
    'Empty property extension',
    'First of the collection cells', 'Rest of the collection cells',
    'Intersection of the class lists and empty group witness', 'Union of the class lists',
    'Disjoint union of class lists', 'Group witnesses for collections',
    'Singleton self-inverse property', 'Rest allowing repeated entries',
    'Restriction on the singleton property',
    'Data property with sole source at 40', 'Data property with sole source at 42',
]
class_labels = [
    'rdfs:Class', 'rdf:Property', 'rdfs:Literal', 'rdfs:Datatype', 'owl:Thing',
    'owl:Nothing', 'owl:DatatypeProperty', 'Singleton property kind',
    'Singleton containing rdf:nil', 'owl:FunctionalProperty', 'owl:InverseFunctionalProperty',
    'owl:SymmetricProperty', 'owl:AsymmetricProperty', 'owl:ReflexiveProperty',
    'owl:IrreflexiveProperty', 'owl:TransitiveProperty',
    'Nonnegative integer representatives', 'XML value representatives',
    'String representatives', 'A second name for the numerical extension'
]


def emit(name, comment, masks, default="0"):
    print(f"/-- {comment} -/")
    print(f"def {name} : Nat → Nat")
    for k, v in sorted(masks.items()):
        if k in IP:
            k = points.index(k)
            print(f"  -- {pred[k]} · {property_labels[k]}")
        else:
            print(f"  -- {kinds[k - 25]} · {class_labels[k - 25]}")
        print(f"  | {k} => 0x{v:X}")
    arg = "_" if default == "0" else "p"
    print(f"  | {arg} => {default}\n")


if __name__ == "__main__":
    lo, classes = find()
    hi = lo | {ix[k]: v for k, v in links({66, 67, 68}).items()}
    assert update(hi, classes) == (lo, classes)
    # For transitive properties even a path in the upper bound must
    # already close in the lower bound. The fixed link 26 → 56 keeps
    # assertionProperty nontransitive, including on the finite sample.
    for p in classes[ix["T"]]:
        assert all((x, z) in lo[p] for x, y in hi[p] for z in IR if (y, z) in hi[p])
    print("""/-
Finite data for a candidate model of OWL 2 RDF-Based Semantics, §5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The 69 indices describe the following representatives.
  0–24   properties
 25–44   classes
    45   rdf:nil
 46–54   values in three groups of three
 55–60   properties with fixed assertion links
 61–63   singleton relation, collection and restriction witnesses
 64–65   two additional data properties
 66–68   resources with variable assertion links

Rows 55 to 59 support respectively the pairs of links
(source, target individual), (source, assertion property),
(target individual, assertion property), (source, target value)
and (target individual, target value). Each of these rows has
the full permitted range for those two links. Row 60 has only
source and target individual links to 55. To keep the domains
of these links unrestricted, point 25 also has source and both
target links, and point 26 has one assertion-property link to 56. No
fixed point has all the links for a negative assertion.

Property indices 0–24 use their own points, and 25–35 use
points 55–65. For a property p, bit width * x + y indicates the pair (x,y).
For a class c, bit x indicates membership of x. All masks are
zero outside their index ranges. These constants alone give
neither a proof of the table conditions nor an interpretation
of the infinite value spaces.
-/
import L4Factoidal.OWL.RdfBased.Model.BitRelation

namespace L4Factoidal.OWL.RdfBased.Model
""")
    emit('lower', 'Property extensions with no assertion links at 66–68.',
         {p: matrix(lo[p]) for p in IP})
    emit('upper', 'Allow every type-correct assertion link at 66–68.',
         {p: matrix(hi[p]) for p in IP if lo[p] != hi[p]}, 'lower p')
    emit('extension', 'Class extensions. N and Real have identical members.',
         {c: mask(classes[c]) for c in IC})
    emit('reversed', 'Transposes of the lower masks. Symmetric matrices are unchanged.',
         {p: matrix(rev(lo[p])) for p in IP if lo[p] != rev(lo[p])}, 'lower p')
    emit('reversedUpper', 'Transposes of the upper masks.',
         {p: matrix(rev(hi[p])) for p in IP if lo[p] != hi[p]}, 'reversed p')
    emit('rows', 'All pairs (x,y) with x in the class. Each selected row is full.',
         {c: matrix(pairs(classes[c], IR)) for c in IC})
    print("""/-- All pairs (x,y) with y in the class. Double the number of
rows up to 64, then overlap two runs to cover every point. -/
def cols (c : Nat) : Nat :=
  let a := extension c
  let b := a ||| (a <<< width)
  let d := b ||| (b <<< (2 * width))
  let e := d ||| (d <<< (4 * width))
  let f := e ||| (e <<< (8 * width))
  let g := f ||| (f <<< (16 * width))
  let h := g ||| (g <<< (32 * width))
  h ||| (h <<< ((width - 64) * width))

end L4Factoidal.OWL.RdfBased.Model""")
