// RDFC-1.0 limit of Hash N-Degree Quads calls
// (https://github.com/danbri/factoidal-core/issues/1565). Owner, 2026-12-09:
// "Low default limit". The engine stops after 1000 calls by default and names
// the limit; the option maxHndqCalls raises it. Plain assertions: they need a
// wasm built from a core commit with the limit.
import test from 'node:test';
import assert from 'node:assert/strict';
import * as f from '../index.mjs';

// A clique of n blank nodes: _:bi <p> _:bj for every i != j. Six nodes need
// more than 1000 calls (the #guard tests in formal/lean4/Wasm/Ops/Canon.lean).
const clique = (n) => {
  let s = '';
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
    if (i !== j) s += `_:b${i} <http://example.org/p> _:b${j} .\n`;
  }
  return s;
};

test('canonicalize stops at the default limit and names it', async () => {
  await assert.rejects(f.canonicalize(clique(6), { format: 'nquads' }),
    /stopped after 1000 calls of Hash N-Degree Quads.*maxHndqCalls/);
});

test('maxHndqCalls raises the limit', async () => {
  const text = await f.canonicalize(clique(6), { format: 'nquads', maxHndqCalls: 1000000 });
  assert.equal(text.split('\n').filter(Boolean).length, 30);
  const hash = await f.canonicalHash(clique(6), { format: 'nquads', maxHndqCalls: 1000000 });
  assert.match(hash, /^[0-9a-f]{64}$/);
});

test('canonicalHash stops at the default limit', async () => {
  await assert.rejects(f.canonicalHash(clique(6), { format: 'nquads' }), /stopped after 1000 calls/);
});

test('a small graph is answered under the default limit', async () => {
  const text = await f.canonicalize(clique(2), { format: 'nquads' });
  assert.equal(text.split('\n').filter(Boolean).length, 2);
});

test('maxHndqCalls must be a whole number of at least 1', async () => {
  await assert.rejects(f.canonicalize(clique(2), { format: 'nquads', maxHndqCalls: 0 }));
  await assert.rejects(f.canonicalize(clique(2), { format: 'nquads', maxHndqCalls: 'many' }));
});
