import test from 'node:test'
import assert from 'node:assert/strict'
import { createServer } from 'node:http'
import { spawn, spawnSync } from 'node:child_process'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'

const CLI = fileURLToPath(new URL('../bin/factoidal.mjs', import.meta.url))
const executable = process.env.FACTOIDAL_TEST_DENO ?? process.execPath
const launcher = process.env.FACTOIDAL_TEST_DENO ? ['run', '--allow-env', '--allow-read', '--allow-net', CLI] : [CLI]
const SELECT = 'SELECT ?name\nWHERE { <urn:alice> <urn:name> ?name }'
const FOCUS = '<urn:alice>'
const RDF = '<urn:alice> <urn:name> "Alice" .'
const RESULT = { head: { vars: ['name'] }, results: { bindings: [{ name: { type: 'literal', value: 'Alice' } }] } }

function run (args, input) {
  const result = spawnSync(executable, [...launcher, ...args], { input, encoding: 'utf8', timeout: 15_000 })
  assert.ifError(result.error)
  return result
}

function fixtures (t) {
  const directory = mkdtempSync(join(tmpdir(), 'factoidal-repl-'))
  t.after(() => rmSync(directory, { recursive: true, force: true }))
  return (name, contents) => {
    const path = join(directory, name)
    writeFileSync(path, contents)
    return path
  }
}

test('the session selects data, buffers SPARQL and exports the one-shot results', (t) => {
  const data = fixtures(t)('data with spaces.ttl', RDF)
  const oneShot = run(['query', '--data', data, '--json', SELECT])
  assert.equal(oneShot.status, 0, oneShot.stderr)
  assert.deepEqual(JSON.parse(oneShot.stdout), RESULT)
  const session = run(['repl'], `.data ${data}\n.context\n.format json\n${SELECT}\n.run\n.quit\n`)
  assert.equal(session.status, 0, session.stderr)
  assert.equal(session.stdout, oneShot.stdout)
  assert.ok(session.stderr.includes(`data ${data}, format table`))
  const graph = run(['repl', '--data', data, '--json'], 'CONSTRUCT WHERE { ?s ?p ?o }')
  assert.equal(graph.status, 0, graph.stderr)
  assert.deepEqual(JSON.parse(graph.stdout), { kind: 'construct', nquads: RDF + '\n' })
})

test('a failed query and source change leave the session usable', (t) => {
  const data = fixtures(t)('data.ttl', RDF)
  const session = run(['repl', '--data', data, '--json'],
    `SELECT nonsense\n.run\n.data ${data}.missing\n${SELECT}\n.run\n.quit\n`)
  assert.equal(session.status, 0, session.stderr)
  assert.match(session.stderr, /factoidal query: /)
  assert.match(session.stderr, /factoidal repl: /)
  assert.deepEqual(JSON.parse(session.stdout), RESULT)
})

test('validation reports and statuses match in one-shot and interactive use', (t) => {
  const write = fixtures(t)
  const data = write('data.ttl', RDF)
  const shacl = (property) => `@prefix sh: <http://www.w3.org/ns/shacl#> .
<urn:Shape> a sh:NodeShape ; sh:targetNode <urn:alice> ;
  sh:property [ sh:path <urn:${property}> ; sh:minCount 1 ] .`
  const shex = (property) => `start = @<urn:Shape>\n<urn:Shape> { <urn:${property}> . }`
  for (const [kind, schema, suffix, parameters] of [
    ['shacl', shacl, 'ttl', []],
    ['shex', shex, 'shex', ['--focus', FOCUS, '--shape', '<urn:Shape>']]
  ]) {
    for (const [label, contents, status] of [
      ['passing', schema('name'), 0],
      ['nonconforming', schema('email'), 4],
      ['malformed', '<<<', 1]
    ]) {
      const file = write(`${label}.${suffix}`, contents)
      const shared = ['--data', data, '--json', ...parameters]
      const oneShot = run([kind, file, ...shared])
      const session = run(['repl', ...shared], `.${kind} ${file}\n.quit\n`)
      assert.equal(oneShot.status, status, oneShot.stderr)
      assert.equal(session.status, status, session.stderr)
      assert.equal(oneShot.stdout, session.stdout)
      if (status === 1) {
        assert.equal(oneShot.stdout, '')
        assert.match(oneShot.stderr, new RegExp(`^factoidal ${kind}: `))
      } else {
        const report = JSON.parse(oneShot.stdout)
        assert.equal(report.conforms, status === 0)
        if (kind === 'shacl') assert.match(report.report, /ValidationReport/)
        else assert.equal(report.focus, FOCUS)
      }
    }
  }
})

test('endpoint selection sends read queries and reports only the endpoint origin', async (t) => {
  const requests = []
  const server = createServer((request, response) => {
    const url = new URL(request.url, 'http://localhost')
    requests.push([request.method, url.searchParams.get('query'), request.headers.accept])
    response.writeHead(200, { 'content-type': 'application/sparql-results+json; charset=utf-8' })
    response.end(JSON.stringify(RESULT))
  })
  await new Promise((resolve, reject) => server.on('error', reject).listen(0, '127.0.0.1', resolve))
  t.after(() => server.close())
  const endpoint = `http://127.0.0.1:${server.address().port}/sparql?key=sample-key`
  async function asyncRun (args, input) {
    const child = spawn(executable, [...launcher, ...args], { timeout: 15_000 })
    let stdout = ''
    let stderr = ''
    child.stdout.setEncoding('utf8').on('data', (chunk) => { stdout += chunk })
    child.stderr.setEncoding('utf8').on('data', (chunk) => { stderr += chunk })
    child.stdin.end(input)
    const status = await new Promise((resolve, reject) => child.on('close', resolve).on('error', reject))
    return { stdout, stderr, status }
  }

  const oneShot = await asyncRun(['query', '--endpoint', endpoint, '--json', SELECT])
  assert.equal(oneShot.status, 0, oneShot.stderr)
  const session = await asyncRun(['repl', '--json'], `.endpoint ${endpoint}\n.context\n${SELECT}\n.run\n.quit\n`)
  assert.equal(session.status, 0, session.stderr)
  assert.equal(session.stdout, oneShot.stdout)
  assert.doesNotMatch(session.stderr, /sample-key/)
  const update = await asyncRun(['query', '--endpoint', endpoint, 'INSERT DATA { <urn:x> <urn:y> <urn:z> }'])
  assert.equal(update.status, 1, update.stderr)
  const injected = await asyncRun(['query', '--endpoint', endpoint + '&update=DROP%20ALL', SELECT])
  assert.equal(injected.status, 1, injected.stderr)
  assert.deepEqual(requests, [
    ['GET', SELECT, 'application/sparql-results+json'],
    ['GET', SELECT, 'application/sparql-results+json']
  ])
})
