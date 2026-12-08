// The agent grants tutorial, as a program that checks each step
// (docs/web/hub/agent-grants-tutorial.md).
//
//   node tests/authz/workload-tutorial.mjs
//
// An agent of another platform gets a token as itself with a Workload
// Authorization Grant, and gets access only to what the storage controller
// grants to it. Two CLI processes run: `factoidal authz-serve` and
// `factoidal lws-serve`. This file plays the agent platform, the agent and
// the storage controller with node:crypto. It decides nothing for the
// servers: the engine does (formal/lean4/L4Factoidal/Authz/Workload.lean,
// LWS/AccessGrants.lean).
//
// Score line: "N pass, M fail, X xfail, S skipped (out of T)".

import { spawn } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { mkdtempSync, rmSync, writeFileSync, readFileSync } from 'node:fs'
import { createServer } from 'node:net'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import {
  TOKEN_EXCHANGE, JWT_TYPE, keyPair, didKeyOf, selfIssued, signJwt, exchangeForm, postForm,
  startDocuments, hostProvider, nowSeconds
} from './fixtures.mjs'

const ISSUE = 'https://github.com/danbri/factoidal-core/issues/1535'
const JWT_BEARER = 'urn:ietf:params:oauth:grant-type:jwt-bearer'
const CLI = fileURLToPath(new URL('../../npm/factoidal/bin/factoidal.mjs', import.meta.url))

let passed = 0
let failed = 0
let xfailed = 0
let skipped = 0

async function check (name, body) {
  try {
    await body()
    passed += 1
    console.log(`  ok    ${name}`)
  } catch (error) {
    failed += 1
    console.log(`  FAIL  ${name}: ${error.message}`)
  }
}

async function xfail (name, issue, body) {
  try {
    await body()
  } catch (error) {
    xfailed += 1
    console.log(`  xfail ${name} (${issue}): ${error.message}`)
    return
  }
  failed += 1
  console.log(`  FAIL  ${name} (unexpected pass: make it a check and update ${issue})`)
}

function assert (condition, message) {
  if (!condition) throw new Error(message)
}

function freePort () {
  return new Promise((resolve) => {
    const s = createServer().listen(0, '127.0.0.1', () => { const p = s.address().port; s.close(() => resolve(p)) })
  })
}

function start (args) {
  const child = spawn(process.execPath, [CLI, ...args], { stdio: ['ignore', 'pipe', 'pipe'], env: { ...process.env, FACTOIDAL_LWS_KEY: '' } })
  return new Promise((resolve, reject) => {
    let out = ''
    let err = ''
    const timer = setTimeout(() => reject(new Error(`no origin printed: ${out} ${err}`)), 60000)
    child.stdout.on('data', (c) => {
      out += c
      const m = /(http:\/\/[^\s]+)/.exec(out)
      if (m) { clearTimeout(timer); resolve({ child, origin: m[1] }) }
    })
    child.stderr.on('data', (c) => { err += c })
    child.on('exit', (code) => { clearTimeout(timer); reject(new Error(`exited ${code}: ${out} ${err}`)) })
  })
}

async function stop (proc) {
  if (proc === null) return
  proc.child.kill('SIGTERM')
  await new Promise((resolve) => proc.child.on('close', resolve))
}

async function main () {
  const base = mkdtempSync(join(process.env.AUTHZ_TEST_TMP || tmpdir(), 'factoidal-workload-'))
  const port = await freePort()
  const root = `http://127.0.0.1:${port}/`
  const storage = `${root}.well-known/lws-storage`
  const note = `${root}note.txt`
  const platform = await startDocuments()
  let authz = null
  let lws = null
  try {
    // Step 1. The agent platform has an issuer with a signing key. Its
    // discovery document and JWK Set are public. Here it is a local server.
    const platformKey = keyPair('ES256', 'platform-1')
    const issuer = hostProvider(platform, '/issuers/iss_demo', platformKey)
    const agentSub = 'wimse://platform.example/issuers/iss_demo/agent/agent_1'
    const agentUri = `${issuer}#workload:${agentSub}`
    const assertion = (claims = {}, { key = platformKey, typ = 'oauth-wag+jwt' } = {}) => {
      const now = nowSeconds()
      return signJwt({ alg: 'ES256', typ, kid: 'platform-1' }, {
        iss: issuer, sub: agentSub, aud: [authz.origin], iat: now, nbf: now - 15, exp: now + 45,
        jti: randomUUID(), tenant: 'my-team', nickname: 'Note helper', ...claims
      }, key)
    }
    const grantToken = (jwt, extra = {}) => postForm(`${authz.origin}/token`, exchangeForm({
      grant_type: JWT_BEARER, resource: storage, assertion: jwt, ...extra
    }))

    // Step 2. The operator of the authorization server registers that issuer.
    const registration = join(base, 'platform.json')
    writeFileSync(registration, JSON.stringify({ issuer, claims: { tenant: 'my-team' } }))
    try {
      authz = await start(['authz-serve', join(base, 'authz'), '--port', '0', '--resource', storage,
        '--workload-issuer', registration, '--allow-http', '--allow-private-fetch', '--quiet'])
    } catch (error) {
      if (/unknown op|not wired|exit(ed)? 3/.test(String(error.message))) {
        skipped += 1
        console.log(`  skip  every step - the wasm module has no authz ops: ${error.message}`)
        return
      }
      throw error
    }

    // Step 3. The storage, with its controller (a did:key of this script).
    const controller = keyPair('ES256')
    const did = didKeyOf(controller)
    lws = await start(['lws-serve', join(base, 'lws'), '--port', String(port), '--issuer', authz.origin, '--owner', did, '--quiet'])
    const controllerAnswer = await postForm(`${authz.origin}/token`, exchangeForm({
      grant_type: TOKEN_EXCHANGE, resource: storage, subject_token_type: JWT_TYPE,
      subject_token: selfIssued(did, controller, { kid: did.slice(8), audience: authz.origin })
    }))
    const owner = { authorization: `Bearer ${controllerAnswer.json.access_token}` }
    let agent = {}

    await check('The metadata lists the grant type and the WAG profile', async () => {
      const meta = await (await fetch(`${authz.origin}/.well-known/oauth-authorization-server`)).json()
      assert(meta.grant_types_supported.includes(JWT_BEARER), JSON.stringify(meta.grant_types_supported))
      assert(JSON.stringify(meta.authorization_grant_profiles_supported) === '["urn:ietf:params:oauth:grant-profile:wag"]', 'profile')
    })
    await check('The controller writes note.txt', async () => {
      const r = await fetch(note, { method: 'PUT', headers: { ...owner, 'content-type': 'text/plain' }, body: 'hello agent' })
      assert(r.ok, `status ${r.status}`)
    })
    await check('The agent gets a token as itself: sub is the agent URI, not a person', async () => {
      const a = await grantToken(assertion())
      assert(a.status === 200, `${a.status} ${a.text}`)
      const claims = JSON.parse(Buffer.from(a.json.access_token.split('.')[1], 'base64url').toString('utf8'))
      assert(claims.sub === agentUri && claims.client_id === agentUri, `sub ${claims.sub}`)
      assert(a.json.expires_in <= 300 && a.json.refresh_token === undefined, a.text)
      agent = { authorization: `Bearer ${a.json.access_token}` }
      console.log(`        agent URI: ${agentUri}`)
    })
    await check('With that token and no grant, the agent cannot read note.txt', async () => {
      const r = await fetch(note, { headers: agent })
      assert(r.status === 403 || r.status === 404, `status ${r.status}`)
    })

    let grant = null
    await check('The controller grants read on note.txt to the agent URI; the agent reads it', async () => {
      const g = await fetch(`${root}.well-known/lws-access-grants/`, {
        method: 'POST',
        headers: { ...owner, 'content-type': 'application/lws+json' },
        body: JSON.stringify({
          '@context': ['https://www.w3.org/ns/lws/v1'],
          type: ['AccessGrant'],
          storage,
          access: [{ type: ['AccessPolicy'], action: ['read'], assignee: agentUri, target: { type: 'StorageResource', value: [note] } }]
        })
      })
      assert(g.status === 201, `grant ${g.status} ${await g.text()}`)
      grant = new URL(g.headers.get('location'), root).href
      const r = await fetch(note, { headers: agent })
      assert(r.status === 200 && (await r.text()) === 'hello agent', `status ${r.status}`)
    })
    await check('The grant is for read: the agent cannot write', async () => {
      const r = await fetch(note, { method: 'PUT', headers: { ...agent, 'content-type': 'text/plain' }, body: 'changed' })
      assert(r.status === 403 || r.status === 404, `status ${r.status}`)
      assert((await (await fetch(note, { headers: owner })).text()) === 'hello agent', 'note.txt changed')
    })
    await check('Another agent of the same platform gets a token but cannot read', async () => {
      const a = await grantToken(assertion({ sub: `${agentSub}2` }))
      assert(a.status === 200, `${a.status} ${a.text}`)
      const r = await fetch(note, { headers: { authorization: `Bearer ${a.json.access_token}` } })
      assert(r.status === 403 || r.status === 404, `status ${r.status}`)
    })
    await check('The controller revokes the grant: the same token cannot read', async () => {
      assert(grant !== null, 'no grant')
      const d = await fetch(grant, { method: 'DELETE', headers: owner })
      assert(d.status === 204, `delete ${d.status}`)
      const r = await fetch(note, { headers: agent })
      assert(r.status === 403 || r.status === 404, `status ${r.status}`)
    })

    const refused = async (name, code, jwt, extra) => check(`Refused (${code}): ${name}`, async () => {
      const a = await grantToken(jwt, extra)
      assert(a.status === 400 && a.json.error === code, `${a.status} ${a.text}`)
    })
    const once = assertion()
    await check('An assertion gives one token', async () => {
      const a = await grantToken(once)
      assert(a.status === 200, `${a.status} ${a.text}`)
    })
    await refused('the same assertion again', 'invalid_grant', once)
    await refused('an assertion of another tenant', 'invalid_grant', assertion({ tenant: 'other-team' }))
    await refused('an issuer that is not registered', 'invalid_grant', assertion({ iss: `${platform.origin}/issuers/iss_other` }))
    await refused('a signature with another key', 'invalid_grant', assertion({}, { key: keyPair('ES256', 'platform-1') }))
    await refused('a JWT with another typ', 'invalid_grant', assertion({}, { typ: 'JWT' }))
    await refused('an assertion for another server', 'invalid_grant', assertion({ aud: ['https://other.example'] }))
    await refused('a scope', 'invalid_scope', assertion(), { scope: 'read' })
    await refused('another resource', 'invalid_target', assertion(), { resource: 'https://other.example/' })

    await xfail('A token names a key of the agent (cnf), so a copied token is refused', ISSUE, async () => {
      const a = await grantToken(assertion())
      const claims = JSON.parse(Buffer.from(a.json.access_token.split('.')[1], 'base64url').toString('utf8'))
      assert(claims.cnf !== undefined, 'the token has no cnf claim')
    })
    await xfail('The browser asks Agent.decide before an agent action', ISSUE, async () => {
      const text = readFileSync(new URL('../../formal/lean4/L4Factoidal/WebDriver/Page.lean', import.meta.url), 'utf8')
      assert(/^import L4Factoidal\.Agent\.Grant/m.test(text), 'WebDriver/Page.lean does not import L4Factoidal.Agent.Grant')
    })
  } finally {
    await stop(lws)
    await stop(authz)
    await platform.close()
    rmSync(base, { recursive: true, force: true })
  }
}

await main()
const total = passed + failed + xfailed + skipped
console.log(`agent grants tutorial: ${passed} pass, ${failed} fail, ${xfailed} xfail, ${skipped} skipped (out of ${total})`)
process.exitCode = failed === 0 && skipped === 0 ? 0 : 1
