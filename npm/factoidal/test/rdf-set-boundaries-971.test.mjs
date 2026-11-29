import test from 'node:test';
import assert from 'node:assert/strict';
import {
  asDefaultGraph, closure, datasetMerge, fromQuads, parse, query, serialize, update,
} from '../index.mjs';

// Audit the hand-offs tracked in https://github.com/danbri/factoidal/issues/971.
const S = '<http://example.test/s>';
const P = '<http://example.test/p>';
const G = '<http://example.test/g>';
const H = '<http://example.test/h>';
const INTEGER = '<http://www.w3.org/2001/XMLSchema#integer>';
const ONE = `"1"^^${INTEGER}`;
const PADDED = `"01"^^${INTEGER}`;
const triple = `${S} ${P} ${ONE}`;
const graphText = `${triple} .\n${triple} .\n${S} ${P} ${PADDED} .\n`;
const count = 'SELECT (COUNT(*) AS ?n) WHERE { ?s ?p ?o }';
const namedCount = 'SELECT (COUNT(*) AS ?n) WHERE { GRAPH ?g { ?s ?p ?o } }';

function own(t, dataset) {
  t.after(() => dataset.dispose());
  return dataset;
}

async function read(t, text, format) {
  return own(t, await parse(text, { format }));
}

async function assertCount(input, sparql, expected, options) {
  const rows = await query(input, sparql, options);
  assert.equal(rows.length, 1);
  assert.equal(rows[0].get('n').value, String(expected));
}

const graphReaders = {
  ntriples: graphText,
  turtle: `${S} ${P} ${ONE}, ${ONE}, ${PADDED} .`,
  nquads: graphText,
  trig: `{ ${S} ${P} ${ONE}, ${ONE}, ${PADDED} . }`,
  rdfxml: `<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#" xmlns:e="http://example.test/">
    <rdf:Description rdf:about="http://example.test/s">
      <e:p rdf:datatype="http://www.w3.org/2001/XMLSchema#integer">1</e:p>
      <e:p rdf:datatype="http://www.w3.org/2001/XMLSchema#integer">01</e:p>
      <e:p rdf:datatype="http://www.w3.org/2001/XMLSchema#integer">1</e:p>
    </rdf:Description></rdf:RDF>`,
  jsonld: JSON.stringify({
    '@id': 'http://example.test/s',
    'http://example.test/p': ['1', '01', '1'].map(value => ({
      '@value': value, '@type': 'http://www.w3.org/2001/XMLSchema#integer',
    })),
  }),
};

for (const [format, input] of Object.entries(graphReaders)) {
  test(`${format} → handle → SELECT preserves literal term identity`, async t => {
    const ds = await read(t, input, format);
    assert.equal(ds.size, 2);
    await assertCount(ds, count, 2);
    await assertCount(ds, 'SELECT (COUNT(DISTINCT ?o) AS ?n) WHERE { ?s ?p ?o }', 2);
    await assertCount(ds, 'SELECT (COUNT(*) AS ?n) WHERE { ?s ?p ?o FILTER(?o = 1) }', 2);
    await assertCount(ds, `SELECT (COUNT(*) AS ?n) WHERE { ?s ?p ?o FILTER(sameTerm(?o, ${ONE})) }`, 1);
  });

  test(`${format} → textual query → graph serialization → reparse`, async t => {
    await assertCount(input, count, 2, { format });
    const output = await serialize(input, { inputFormat: format, format: 'ntriples' });
    assert.deepEqual(output.trim().split('\n').sort(), [
      `${S} ${P} ${PADDED} .`, `${triple} .`,
    ].sort());
    const ds = await read(t, output, 'ntriples');
    assert.equal(ds.size, 2);
    await assertCount(ds, count, 2);
  });
}

const namedText = `${triple} ${G} .\n${triple} ${G} .\n${triple} ${H} .\n`;

test('named graphs → handle → projection retains legitimate SELECT duplicates', async t => {
  const ds = await read(t, namedText, 'nquads');
  assert.equal(ds.size, 2);
  const pattern = 'WHERE { GRAPH ?g { ?s ?p ?o } }';
  const rows = await ds.query(`SELECT ?o ${pattern}`);
  assert.deepEqual(rows.map(row => row.get('o').value), ['1', '1']);
  assert.equal((await ds.query(`SELECT DISTINCT ?o ${pattern}`)).length, 1);
  await assertCount(ds, namedCount, 2);
  await assertCount(ds, count, 0);
});

test('named graphs → FROM merge → SELECT sees one active triple', async t => {
  const ds = await read(t, namedText, 'nquads');
  await assertCount(ds, `SELECT (COUNT(*) AS ?n) FROM ${G} FROM ${H} WHERE { ?s ?p ?o }`, 1);
});

for (const format of ['nquads', 'trig', 'jsonld']) {
  test(`named graphs → ${format} writer → reparse preserves quad membership`, async t => {
    const ds = await read(t, namedText, 'nquads');
    const roundTrip = await read(t, await ds.serialize({ format }), format);
    assert.equal(roundTrip.size, 2);
    assert.equal(roundTrip.toNQuads(), ds.toNQuads());
    await assertCount(roundTrip, namedCount, 2);
  });
}

for (const [operation, sparql] of [
  ['CONSTRUCT', 'CONSTRUCT { ?s ?p ?o } WHERE { GRAPH ?g { ?s ?p ?o } }'],
  ['default-graph DESCRIBE', `DESCRIBE ${S}`],
]) {
  test(`${operation} → graph writer has one line per RDF term`, async t => {
    const input = operation === 'CONSTRUCT' ? namedText : graphText;
    const ds = await read(t, input, 'nquads');
    const output = own(t, await ds.query(sparql));
    assert.equal(output.size, operation === 'CONSTRUCT' ? 1 : 2);
    const expected = operation === 'CONSTRUCT'
      ? [`${triple} .`] : [`${S} ${P} ${PADDED} .`, `${triple} .`];
    assert.deepEqual(output.toNQuads().trim().split('\n').sort(), expected.sort());
  });
}

test('named graphs → explicit default graph → writer → query', async t => {
  const source = await read(t, namedText, 'nquads');
  const flat = own(t, asDefaultGraph(source));
  assert.equal(flat.size, 1);
  const written = await flat.serialize({ format: 'ntriples' });
  assert.equal(written.trim(), `${triple} .`);
  const ds = await read(t, written, 'ntriples');
  await assertCount(ds, count, 1);
  await assertCount(source, namedCount, 2);
});

test('RDF/JS quads → insertion → deletion preserves graph position', async t => {
  const parsed = await read(t, namedText, 'nquads');
  const [first, second] = [...parsed];
  const ds = own(t, await fromQuads([first, first, second, second]));
  assert.equal(ds.size, 2);
  ds.add(first);
  await assertCount(ds, namedCount, 2);
  ds.delete(first);
  assert.equal(ds.size, 1);
  assert.equal([...ds][0].graph.value, second.graph.value);
  assert.equal(parsed.size, 2);
});

test('query result multiplicity → UPDATE templates → graph stores once', async t => {
  const ds = await read(t, namedText, 'nquads');
  const changed = own(t, await update(ds,
    'INSERT { ?s ?p ?o } WHERE { GRAPH ?g { ?s ?p ?o } }'));
  assert.equal(changed.size, 3);
  await assertCount(changed, count, 1);
  await assertCount(changed, namedCount, 2);
  await assertCount(ds, count, 0);
  await changed.update(`DELETE DATA { ${triple} . }`);
  assert.equal(changed.size, 2);
  await assertCount(changed, count, 0);
});

test('TriG empty named graphs survive query, update and TriG round trip', async t => {
  const ds = await read(t, `${G} { }\n${H} { ${triple} . }`, 'trig');
  await ds.update(`DELETE DATA { GRAPH ${H} { ${triple} . } }`);
  assert.equal(ds.size, 0);
  const roundTrip = await read(t, await ds.serialize({ format: 'trig' }), 'trig');
  const rows = await roundTrip.query('SELECT ?g WHERE { GRAPH ?g {} }');
  assert.deepEqual(rows.map(row => row.get('g').value).sort(), ['http://example.test/g', 'http://example.test/h']);
});

test('one blank node shared as subject and graph name survives N-Quads round trip', async t => {
  const source = await read(t, `_:x ${P} ${ONE} .\n_:x ${P} ${ONE} _:x .\n`, 'nquads');
  const ds = await read(t, await source.serialize({ format: 'nquads' }), 'nquads');
  assert.equal(ds.size, 2);
  assert.equal(await ds.query(`ASK { ?b ${P} ?o . GRAPH ?b { ?b ${P} ?o } }`), true);
});

test('independent blank-node documents → merge → writer → query keep two nodes', async t => {
  const text = `_:x ${P} ${ONE} .\n`;
  const left = await read(t, text, 'ntriples');
  const right = await read(t, text, 'ntriples');
  const merged = own(t, await datasetMerge(left, right));
  assert.equal(merged.size, 2);
  const roundTrip = await read(t, await merged.serialize({ format: 'nquads' }), 'nquads');
  await assertCount(roundTrip, 'SELECT (COUNT(DISTINCT ?s) AS ?n) WHERE { ?s ?p ?o }', 2);
});

for (const regime of ['rdfs', 'owl-rl']) {
  test(`${regime}: duplicate derivations → closure → writer → query`, async t => {
    const ds = await read(t, `@prefix r: <http://www.w3.org/2000/01/rdf-schema#> .
      <urn:A> r:subClassOf <urn:B>, <urn:C> .
      <urn:B> r:subClassOf <urn:D> .
      <urn:C> r:subClassOf <urn:D> .
      <urn:s> a <urn:A> .`, 'turtle');
    const inferred = own(t, await closure(ds, regime));
    const text = await inferred.serialize({ format: 'nquads' });
    const lines = text.trim().split('\n');
    assert.equal(lines.filter(line => line === '<urn:s> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <urn:D> .').length, 1);
    const dsAgain = await read(t, text, 'nquads');
    await assertCount(dsAgain, 'SELECT (COUNT(*) AS ?n) WHERE { <urn:s> a <urn:D> }', 1);
  });
}

for (const format of ['turtle', 'rdfxml']) {
  test(`named graphs → ${format} implicit flattening → graph reader`, async t => {
    const marker = 'flattening-cardinality-probe';
    const ds = await read(t, `${S} ${P} "${marker}" ${G} .\n${S} ${P} "${marker}" ${H} .\n`, 'nquads');
    const written = await ds.serialize({ format });
    const roundTrip = await read(t, written, format);
    await assertCount(roundTrip, count, 1);
    await assertCount(ds, namedCount, 2);

    // Reparse alone hides this defect because the reader removes both copies.
    await t.test('writer emits the flattened triple once', {
      todo: 'Sink.flatten repeats a triple shared by two graphs (factoidal#971)',
    }, () => {
      assert.equal(written.split(marker).length - 1, 1);
    });
  });
}

test('N-Triples refuses named graphs before writing any triples', async t => {
  const ds = await read(t, namedText, 'nquads');
  await assert.rejects(ds.serialize({ format: 'ntriples' }), /named graph/);
});

test('RDF 1.2 → nested triple terms → SPARQL 1.2 → writer → reparse', async t => {
  const term = `<<( ${S} ${P} <<( ${S} ${P} ${ONE} )>> )>>`;
  const nt = `${S} <urn:reports> ${term} .\n`;
  const source = own(t, await parse(nt.repeat(2), { format: 'ntriples12' }));
  const written = await source.serialize({ format: 'ntriples', version: '1.2' });
  assert.equal(written.trim(), nt.trim());
  const roundTrip = own(t, await parse(written, { format: 'ntriples12' }));
  assert.equal(roundTrip.size, 1);
  assert.equal(await roundTrip.query(`ASK { ${S} <urn:reports> ${term} }`, { sparql12: true }), true);
  assert.equal(await roundTrip.query(`ASK { ${S} ${P} ?o }`), false);
  await assert.rejects(roundTrip.serialize({ format: 'ntriples', version: '1.1' }), /RDF 1\.2/);
});

test('SHACL maxCount counts distinct RDF value nodes after reading', async t => {
  const duplicate = await read(t, `${triple} .\n${triple} .\n`, 'ntriples');
  const twoTerms = await read(t, graphText, 'ntriples');
  const shapes = `@prefix sh: <http://www.w3.org/ns/shacl#> .
    <urn:Shape> a sh:NodeShape ; sh:targetNode ${S} ;
      sh:property [ sh:path ${P} ; sh:maxCount 1 ] .`;
  const valid = await duplicate.validateShacl(shapes, { format: 'turtle' });
  own(t, valid.report);
  assert.equal(valid.conforms, true);
  const invalid = await twoTerms.validateShacl(shapes, { format: 'turtle' });
  own(t, invalid.report);
  assert.equal(invalid.conforms, false);
});

test('ShEx single-arc cardinality sees one triple after parsing a repetition', async t => {
  const duplicate = await read(t, `${triple} .\n${triple} .\n`, 'ntriples');
  const twoTerms = await read(t, graphText, 'ntriples');
  const schema = `start = @<urn:Shape>\n<urn:Shape> { ${P} . }`;
  assert.equal(await duplicate.validateShex(schema, { focus: S }), true);
  assert.equal(await twoTerms.validateShex(schema, { focus: S }), false);
});
