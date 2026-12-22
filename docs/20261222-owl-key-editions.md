# Comparing OWL 2 key semantics, 22 December 2026

[DirectKeyEditions](../formal/lean4/L4Factoidal/OWL/DirectKeyEditions.lean)
compares Table 9 of the [2009 Direct Semantics](https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/)
with the [2012 Direct Semantics](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/).
It uses one disambiguated structural syntax and common datatype meanings.
It isolates the change to keys. It makes no comparison of the editions'
complete grammars, datatype requirements or test catalogues.

In 2009 the names in an ontology's axiom closure determine ISNAMED.
Premise and conclusion can have different sets of such names. In 2012
NAMED is fixed by the interpretation through the whole question.

## Consistency

`DS.FirstEdition.satisfiable_iff` proves consistency equivalence when
every individual name in the closure belongs to the vocabulary. The
vocabulary can contain additional names. Models can differ. To turn a
2009 model into a 2012 model, keep all mentioned names fixed. Interpret
the extra names at a single already named object. If none exists, pick
one object of the nonempty domain and let it be the sole member of
NAMED. A key comparing two members of that singleton always holds.
The construction leaves the extensions of classes and properties alone.

## Entailment

For closures with individual names in scope the following are sufficient
conditions for transferring a positive answer.

| Direction | Condition | Theorem in `DS.FirstEdition` |
| --- | --- | --- |
| 2012 to 2009 | Every individual name in the conclusion occurs in the premise | `entails_of_second` |
| 2012 to 2009 | The premise contains no keys | `entails_of_second_keyFree` |
| 2009 to 2012 | The conclusion contains no keys | `entails_second_of_first` |
| Both | The conclusion contains no keys and introduces no individual names | `entails_iff` |

[DirectKeyTests](../formal/lean4/L4Factoidal/OWL/DirectKeyTests.lean)
checks the two converse failures. Consider a key on `owl:Thing` whose
only property is `owl:topObjectProperty`. It mentions no individual names.

* Use the key as the premise and ask whether two vocabulary names denote
  the same object. In 2012 the shared named value forces equality. In
  2009 the key sees no named objects and the two can be distinct.
* Use the empty premise and ask whether it entails that key. In 2009 the
  key has no named objects to compare. In 2012 two distinct named objects
  sharing a value give a counterexample.

Run `lake build L4Factoidal.OWL.DirectKeyTests` from `formal/lean4`.
These are proofs over interpretations. No 2009 test result is inferred
from an answer to a 2012 catalogue task.
