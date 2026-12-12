import test from 'node:test';
import assert from 'node:assert/strict';
import { owlIsConsistent, owlEntails } from '../index.mjs';

const OWL = 'http://www.w3.org/2002/07/owl#';
const RDF = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#';
const RDFS = 'http://www.w3.org/2000/01/rdf-schema#';
const same = (a, b) => `<urn:${a}> <${OWL}sameAs> <urn:${b}> .\n`;
const different = (a, b) => `<urn:${a}> <${OWL}differentFrom> <urn:${b}> .\n`;
const options = { format: 'ntriples' };

for (const [name, input] of [
  ['sameAs and differentFrom', same('a', 'b') + different('a', 'b')],
  ['reversed differentFrom', same('a', 'b') + different('b', 'a')],
  ['self differentFrom', different('a', 'a')],
  ['transitive sameAs and differentFrom', same('a', 'b') + same('b', 'c') + different('a', 'c')],
]) {
  test(`OWL consistency rejects ${name}`, async () => {
    const answer = await owlIsConsistent(input, options);
    assert.equal(answer.consistent, false);
    assert.match(answer.reason, /contradiction/);
  });
}

for (const [name, input] of [
  ['sameAs alone', same('a', 'b')],
  ['differentFrom alone', different('a', 'b')],
  ['ordinary class membership', `<urn:a> <${RDF}type> <urn:C> .`],
]) {
  // A checked finite model (https://github.com/danbri/factoidal/issues/960).
  test(`OWL consistency answers true with a checked model for ${name}`, async () => {
    const answer = await owlIsConsistent(input, options);
    assert.equal(answer.consistent, true);
    assert.equal(answer.reason, undefined);
  });
}

// This ontology is inconsistent. Negative property assertions are outside the
// checked reader, so refusal is an API-contract pass, not a conformance pass.
// The missing inconsistency verdict remains a recorded capability gap.
test('OWL consistency refuses negative property assertions outside its checked fragment', async () => {
  const input = `<urn:a> <urn:p> <urn:b> .\n` +
    `_:n <${RDF}type> <${OWL}NegativePropertyAssertion> .\n` +
    `_:n <${OWL}sourceIndividual> <urn:a> .\n` +
    `_:n <${OWL}assertionProperty> <urn:p> .\n` +
    `_:n <${OWL}targetIndividual> <urn:b> .\n`;
  const answer = await owlIsConsistent(input, options);
  assert.equal(answer.consistent, null);
  assert.match(answer.reason, /^unsupported-syntax:/);
});

test('OWL entailment still returns a closure consequence', async () => {
  const premise = `<urn:a> <${RDF}type> <urn:C> .\n` +
    `<urn:C> <${RDFS}subClassOf> <urn:D> .\n`;
  const answer = await owlEntails(premise, `<urn:a> <${RDF}type> <urn:D> .`, options);
  assert.equal(answer.entailed, true);
  assert.equal(answer.via, 'closure');
});

test('OWL Direct entailment never infers a class from an annotation domain', async () => {
  const premise = `<urn:a> <${RDF}type> <${OWL}NamedIndividual> .\n` +
    `<urn:C> <${RDF}type> <${OWL}Class> .\n` +
    `<urn:ann> <${RDF}type> <${OWL}AnnotationProperty> .\n` +
    `<urn:p> <${RDF}type> <${OWL}ObjectProperty> .\n` +
    `<urn:ann> <${RDFS}domain> <urn:C> .\n` +
    '<urn:a> <urn:ann> "note" .\n';
  const goal = `<urn:a> <${RDF}type> <urn:C> .`;
  const original = await owlEntails(premise, goal, options);
  assert.equal(original.entailed, false);
  assert.match(original.reason, /^countermodel:/);
  // In Direct Semantics the class may still be empty. This assertion is
  // outside the checked reader. Previously the fallback used RDF domain.
  const extended = await owlEntails(premise + '<urn:a> <urn:p> <urn:a> .\n', goal, options);
  assert.equal(extended.entailed, null);
  assert.match(extended.reason, /unsupported syntax/);
});

test('OWL entailment answers false only with a checked countermodel', async () => {
  const answer = await owlEntails(
    `<urn:a> <${RDF}type> <urn:C> .`,
    `<urn:a> <${RDF}type> <urn:D> .`, options);
  assert.equal(answer.entailed, false);
  assert.equal(answer.via, 'refutation');
  assert.match(answer.reason, /^countermodel:/);
});

test('OWL entailment answers false for an empty premise with a checked countermodel', async () => {
  const answer = await owlEntails('', `<urn:a> <${RDF}type> <urn:C> .`, { ...options, fuel: 0 });
  assert.equal(answer.entailed, false);
  assert.match(answer.reason, /^countermodel:/);
});

test('OWL entailment does not claim a countermodel for an unproved data assertion', async () => {
  const answer = await owlEntails('', '<urn:a> <urn:p> "value" .', options);
  assert.equal(answer.entailed, null);
  assert.equal(answer.via, 'refutation');
  assert.match(answer.reason, /^incomplete-search:/);
});

const cyclic = `<urn:i> <${RDF}type> <urn:A> .\n` +
  `<urn:A> <${RDFS}subClassOf> _:r .\n` +
  `_:r <${OWL}onProperty> <urn:p> .\n` +
  `_:r <${OWL}someValuesFrom> <urn:A> .\n`;

test('OWL consistency reads someValuesFrom: fuel 1 is a budget-out, the default fuel a checked model', async () => {
  const short = await owlIsConsistent(cyclic, { ...options, fuel: 1 });
  assert.equal(short.consistent, null);
  assert.match(short.reason, /^budget-out:.*fuel 1 /);
  const answer = await owlIsConsistent(cyclic, options);
  assert.equal(answer.consistent, true);
  assert.equal(answer.reason, undefined);
});

test('OWL consistency refutes a direct contradiction at every fuel', async () => {
  const input = same('a', 'b') + different('a', 'b');
  for (const fuel of [0, 1, 20000]) {
    const answer = await owlIsConsistent(input, { ...options, fuel });
    assert.equal(answer.consistent, false);
    assert.match(answer.reason, /checked certificate/);
  }
});

test('OWL entailment budget exhaustion remains distinct from incomplete search', async () => {
  const answer = await owlEntails(cyclic, `<urn:a> <${RDF}type> <urn:C> .`,
    { ...options, fuel: 0 });
  assert.equal(answer.entailed, null);
  assert.equal(answer.via, 'refutation');
  assert.match(answer.reason, /^budget-out:.*fuel 0 /);
});

// C and D name both classes and individuals. Their individual denotations
// can agree while C's class extension contains x and D's is empty.
const punning = `<urn:C> <${RDF}type> <${OWL}Class> .\n` +
  `<urn:C> <${RDF}type> <${OWL}NamedIndividual> .\n` +
  `<urn:D> <${RDF}type> <${OWL}Class> .\n` +
  `<urn:D> <${RDF}type> <${OWL}NamedIndividual> .\n` +
  same('C', 'D') + `<urn:C> <${OWL}disjointWith> <urn:D> .\n` +
  `<urn:x> <${RDF}type> <${OWL}NamedIndividual> .\n` +
  `<urn:x> <${RDF}type> <urn:C> .\n`;

test('OWL consistency refuses disjoint-class syntax without applying RDF punning substitution', async () => {
  const answer = await owlIsConsistent(punning, options);
  assert.equal(answer.consistent, null);
  assert.match(answer.reason, /^unsupported-syntax:/);
});

test('OWL entailment does not substitute sameAs into a punned class name', async () => {
  const answer = await owlEntails(punning, `<urn:x> <${RDF}type> <urn:D> .`, options);
  assert.equal(answer.entailed, null);
  assert.match(answer.reason, /unsupported-punning/);
});

test('OWL punning across premise and conclusion is indeterminate', async () => {
  const answer = await owlEntails(same('C', 'D'), `<urn:x> <${RDF}type> <urn:C> .`, options);
  assert.equal(answer.entailed, null);
  assert.match(answer.reason, /unsupported-punning/);
});
