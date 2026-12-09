// A pod with a tool that has its own identity: a local Workload Identity
// Provider (`factoidal wag-idp`), the authorization server
// (`factoidal authz-serve --workload-issuer`) and an LWS storage
// (`factoidal lws-serve`) with access grants. Tracking:
// https://github.com/danbri/factoidal-core/issues/1590. Record:
// docs/designissues/2026-12-09-pod-access-for-tools.md.
//
//   node tests/authz/wag-pod.mjs
//
// The tool "qwen-enricher" reads /foafnaut/bookmarks/ and /foafnaut/history/
// and writes only in /foafnaut/enrichment/qwen/. Its grant uses the
// ContainerAndMembers target (L4Factoidal/LWS/AccessPolicy.lean). This file
// plays the storage controller and the tool; every decision is the engine's.
//
// The last part checks, with recorded token SHAPES (claims as GitHub Actions
// and Fly.io document them, signed here with a local RSA key: no real token
// is requested), whether authz-serve accepts those workload tokens as they
// are, and which check refuses them.
//
// Score line: "N pass, M fail, X xfail, S skipped (out of T)".

import { spawn, execFile } from 'node:child_process'
import { generateKeyPairSync, randomUUID, sign } from 'node:crypto'
import { mkdtempSync, rmSync, writeFileSync, statSync } from 'node:fs'
import { createServer } from 'node:net'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import {
  TOKEN_EXCHANGE, JWT_TYPE, ID_TOKEN_TYPE, keyPair, didKeyOf, selfIssued, exchangeForm, postForm,
  nowSeconds, b64url
} from './fixtures.mjs'

const ISSUE = 'https://github.com/danbri/factoidal-core/issues/1590'
const JWT_BEARER = 'urn:ietf:params:oauth:grant-type:jwt-bearer'
const CONTAINER_AND_MEMBERS = 'https://danbri.github.io/factoidal/ns/lws-ext#ContainerAndMembers'
const CLI = fileURLToPath(new URL('../../npm/factoidal/bin/factoidal.mjs', import.meta.url))
const WIP = 'https://wip.example/danbri'
const TOOL = 'qwen-enricher'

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

const ENV = { ...process.env, FACTOIDAL_LWS_KEY: '' }

function cli (args) {
  return new Promise((resolve) => {
    execFile(process.execPath, [CLI, ...args], { env: ENV, timeout: 120000 }, (error, stdout, stderr) => {
      resolve({ code: error === null ? 0 : (error.code ?? 1), stdout: String(stdout), stderr: String(stderr) })
    })
  })
}

function start (args) {
  const child = spawn(process.execPath, [CLI, ...args], { stdio: ['ignore', 'pipe', 'pipe'], env: ENV })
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

const claimsOf = (jwt) => JSON.parse(Buffer.from(jwt.split('.')[1], 'base64url').toString('utf8'))
const headerOf = (jwt) => JSON.parse(Buffer.from(jwt.split('.')[0], 'base64url').toString('utf8'))

/** The agent URI that L4Factoidal/Authz/Workload.lean agentUri makes. */
function agentUriOf (iss, sub) {
  const plain = /[A-Za-z0-9\-._~:/@]/
  let enc = ''
  for (const b of Buffer.from(sub, 'utf8')) {
    const c = String.fromCharCode(b)
    enc += b < 128 && plain.test(c) ? c : '%' + b.toString(16).toUpperCase().padStart(2, '0')
  }
  return `${iss}#workload:${enc}`
}

/** An RS256 key pair and a JWT signer, for the recorded token shapes. */
function rsaPair (kid) {
  const { privateKey, publicKey } = generateKeyPairSync('rsa', { modulusLength: 2048 })
  return { kid, privateKey, jwk: { ...publicKey.export({ format: 'jwk' }), kid, alg: 'RS256', use: 'sig' } }
}
function signRs256 (header, claims, pair) {
  const input = `${b64url(JSON.stringify(header))}.${b64url(JSON.stringify(claims))}`
  return `${input}.${b64url(sign('sha256', Buffer.from(input), pair.privateKey))}`
}

async function main () {
  const base = mkdtempSync(join(process.env.AUTHZ_TEST_TMP || tmpdir(), 'factoidal-wag-pod-'))
  const port = await freePort()
  const root = `http://127.0.0.1:${port}/`
  const storage = `${root}.well-known/lws-storage`
  const wipDir = join(base, 'wip')
  let authz = null
  let lws = null
  try {
    // 1. The local Workload Identity Provider: key, registration.
    const reg = await cli(['wag-idp', wipDir, '--issuer', WIP])
    if (reg.code !== 0 && /unknown op|wagIdp|not wired/.test(reg.stderr + reg.stdout)) {
      skipped += 1
      console.log(`  skip  every step - the wasm module has no wagIdp op: ${reg.stderr.trim()}`)
      return
    }
    await check('wag-idp makes a key file (mode 0600) and prints a registration with a public key only', async () => {
      assert(reg.code === 0, `exit ${reg.code}: ${reg.stderr}`)
      const r = JSON.parse(reg.stdout)
      assert(r.issuer === WIP, r.issuer)
      assert(Array.isArray(r.jwks.keys) && r.jwks.keys.length === 1, JSON.stringify(r.jwks))
      const k = r.jwks.keys[0]
      assert(k.kty === 'EC' && k.crv === 'P-256' && k.alg === 'ES256' && k.d === undefined, JSON.stringify(k))
      assert((statSync(join(wipDir, 'wag-idp-keys.json')).mode & 0o777) === 0o600, 'mode')
    })
    await check('A second run keeps the key', async () => {
      const again = await cli(['wag-idp', wipDir, '--issuer', WIP])
      assert(again.code === 0 && JSON.parse(again.stdout).jwks.keys[0].kid === JSON.parse(reg.stdout).jwks.keys[0].kid, again.stderr)
    })
    const registration = join(base, 'wip.json')
    writeFileSync(registration, reg.stdout)

    // Registrations for the recorded GitHub Actions and Fly.io token shapes:
    // the real issuer identifiers, a local test key given in the
    // registration (so no fetch is made), and a required claim.
    const gh = rsaPair('gh-1')
    const fly = rsaPair('fly-1')
    const GH_ISS = 'https://token.actions.githubusercontent.com'
    const FLY_ISS = 'https://oidc.fly.io/example-org'
    const ghReg = join(base, 'gh.json')
    const flyReg = join(base, 'fly.json')
    writeFileSync(ghReg, JSON.stringify({ issuer: GH_ISS, jwks: { keys: [gh.jwk] }, claims: { repository: 'danbri/factoidal-core' } }))
    writeFileSync(flyReg, JSON.stringify({ issuer: FLY_ISS, jwks: { keys: [fly.jwk] }, claims: { org_name: 'example-org' } }))

    // 2. The authorization server and the storage.
    authz = await start(['authz-serve', join(base, 'authz'), '--port', '0', '--resource', storage,
      '--workload-issuer', registration, '--workload-issuer', ghReg, '--workload-issuer', flyReg, '--quiet'])
    const controller = keyPair('ES256')
    const did = didKeyOf(controller)
    lws = await start(['lws-serve', join(base, 'lws'), '--port', String(port), '--issuer', authz.origin, '--owner', did, '--quiet'])
    const controllerAnswer = await postForm(`${authz.origin}/token`, exchangeForm({
      grant_type: TOKEN_EXCHANGE, resource: storage, subject_token_type: JWT_TYPE,
      subject_token: selfIssued(did, controller, { kid: did.slice(8), audience: authz.origin })
    }))
    const owner = { authorization: `Bearer ${controllerAnswer.json.access_token}` }
    const put = (path, body, headers) => fetch(root + path, { method: 'PUT', headers: { ...headers, 'content-type': 'text/turtle' }, body })
    const tokenFor = (assertion) => postForm(`${authz.origin}/token`, exchangeForm({ grant_type: JWT_BEARER, resource: storage, assertion }))
    const signFor = async (sub, extra = []) => {
      const r = await cli(['wag-idp', wipDir, '--issuer', WIP, '--sign', sub, '--aud', authz.origin, ...extra])
      assert(r.code === 0, `wag-idp --sign exit ${r.code}: ${r.stderr}`)
      return r.stdout.trim()
    }

    await check('The controller writes bookmarks, history and a private file', async () => {
      for (const [path, body] of [['foafnaut/bookmarks/b1.ttl', '<#b1> a <#Bookmark> .'],
        ['foafnaut/history/h1.ttl', '<#h1> a <#Visit> .'], ['foafnaut/enrichment/qwen/README.ttl', '<> a <#Folder> .'],
        ['private/notes.ttl', '<#n> a <#Note> .']]) {
        const r = await put(path, body, owner)
        assert(r.ok, `${path}: ${r.status}`)
      }
    })

    // 3. The tool gets a token as itself.
    const agentUri = agentUriOf(WIP, TOOL)
    const assertion = await signFor(TOOL)
    let tool = {}
    await check('The assertion has the WAG header and claims (typ, aud = the authorization server, 120 s)', async () => {
      const h = headerOf(assertion)
      const c = claimsOf(assertion)
      assert(h.typ === 'oauth-wag+jwt' && h.alg === 'ES256' && typeof h.kid === 'string', JSON.stringify(h))
      assert(c.iss === WIP && c.sub === TOOL && JSON.stringify(c.aud) === JSON.stringify([authz.origin]), JSON.stringify(c))
      assert(c.exp - c.iat === 120 && typeof c.jti === 'string' && c.jti.length === 32, JSON.stringify(c))
    })
    await check('The tool exchanges the assertion: its token names the agent URI', async () => {
      const a = await tokenFor(assertion)
      assert(a.status === 200, `${a.status} ${a.text}`)
      const c = claimsOf(a.json.access_token)
      assert(c.sub === agentUri && c.client_id === agentUri, `sub ${c.sub}`)
      assert(JSON.stringify(c.aud) === JSON.stringify([storage]) && a.json.expires_in <= 300, a.text)
      tool = { authorization: `Bearer ${a.json.access_token}` }
      console.log(`        agent URI: ${agentUri}`)
    })
    await check('Before a grant the tool reads nothing', async () => {
      const r = await fetch(`${root}foafnaut/bookmarks/b1.ttl`, { headers: tool })
      assert(r.status === 403, `status ${r.status}`)
    })

    // 4. The controller grants: read on bookmarks and history, write in its folder.
    let grant = null
    await check('The controller makes the grant (ContainerAndMembers targets)', async () => {
      const g = await fetch(`${root}.well-known/lws-access-grants/`, {
        method: 'POST',
        headers: { ...owner, 'content-type': 'application/lws+json' },
        body: JSON.stringify({
          '@context': ['https://www.w3.org/ns/lws/v1'],
          type: ['AccessGrant'],
          storage,
          access: [
            { type: ['AccessPolicy'], action: ['read'], assignee: agentUri,
              target: { type: CONTAINER_AND_MEMBERS, value: [`${root}foafnaut/bookmarks/`, `${root}foafnaut/history/`] } },
            { type: ['AccessPolicy'], action: ['read', 'create', 'modify', 'delete'], assignee: agentUri,
              target: { type: CONTAINER_AND_MEMBERS, value: [`${root}foafnaut/enrichment/qwen/`] } }
          ]
        })
      })
      assert(g.status === 201, `grant ${g.status} ${await g.text()}`)
      grant = new URL(g.headers.get('location'), root).href
    })
    const status = async (method, path, body) => (await fetch(root + path, {
      method, headers: { ...tool, ...(body === undefined ? {} : { 'content-type': 'text/turtle' }) }, body
    })).status
    await check('The tool reads bookmarks (200)', async () => {
      const r = await fetch(`${root}foafnaut/bookmarks/b1.ttl`, { headers: tool })
      assert(r.status === 200 && (await r.text()).includes('Bookmark'), `status ${r.status}`)
    })
    await check('The tool reads history and the bookmarks listing (200)', async () => {
      assert(await status('GET', 'foafnaut/history/h1.ttl') === 200, 'history')
      assert(await status('GET', 'foafnaut/bookmarks/') === 200, 'listing')
    })
    await check('The tool writes in its folder (201, then 204)', async () => {
      const s1 = await status('PUT', 'foafnaut/enrichment/qwen/b1.ttl', '<#b1> <#topic> "lean" .')
      assert(s1 === 201, `create ${s1}`)
      const s2 = await status('PUT', 'foafnaut/enrichment/qwen/b1.ttl', '<#b1> <#topic> "rdf" .')
      assert(s2 === 204 || s2 === 200, `replace ${s2}`)
      const s3 = await status('PUT', 'foafnaut/enrichment/qwen/2026/12/b1.ttl', '<#b1> <#topic> "rdf" .')
      assert(s3 === 201, `nested ${s3}`)
    })
    await check('The tool cannot write elsewhere (403)', async () => {
      for (const [m, p] of [['PUT', 'foafnaut/bookmarks/new.ttl'], ['PUT', 'foafnaut/bookmarks/b1.ttl'],
        ['PUT', 'foafnaut/enrichment/other/x.ttl'], ['PUT', 'foafnaut/enrichment/qwen-other/x.ttl'],
        ['DELETE', 'foafnaut/history/h1.ttl'], ['PUT', 'private/notes.ttl']]) {
        const s = await status(m, p, m === 'PUT' ? '<#x> <#y> "z" .' : undefined)
        assert(s === 403, `${m} ${p}: ${s}`)
      }
    })
    await check('The tool cannot read outside its grant (403)', async () => {
      assert(await status('GET', 'private/notes.ttl') === 403, 'private')
      assert(await status('GET', '.acl') === 403, 'acl')
    })
    await check('The controller sees what the tool wrote', async () => {
      const r = await fetch(`${root}foafnaut/enrichment/qwen/b1.ttl`, { headers: owner })
      assert(r.status === 200 && (await r.text()).includes('rdf'), `status ${r.status}`)
    })

    // 5. The assertion and its limits.
    const refused = async (name, code, jwt) => check(`Refused (${code}): ${name}`, async () => {
      const a = await tokenFor(jwt)
      assert(a.status === 400 && a.json.error === code, `${a.status} ${a.text}`)
    })
    await refused('the same assertion again', 'invalid_grant', assertion)
    const { openWorkloadIdp } = await import('../../npm/factoidal/authz/wag-idp.mjs')
    const idp = await openWorkloadIdp({ dir: wipDir, issuer: WIP, storageKey: '' })
    await refused('an expired assertion (made 600 s ago, life 120 s)', 'invalid_grant',
      idp.sign({ sub: TOOL, aud: authz.origin, now: nowSeconds() - 600 }).assertion)
    await refused('an assertion for another authorization server', 'invalid_grant',
      idp.sign({ sub: TOOL, aud: 'https://other.example' }).assertion)
    await check('The provider refuses a life above 600 s and a reserved claim', async () => {
      const long = await cli(['wag-idp', wipDir, '--issuer', WIP, '--sign', TOOL, '--aud', authz.origin, '--life', '601'])
      assert(long.code !== 0 && /life/.test(long.stderr), long.stderr)
      const res = await cli(['wag-idp', wipDir, '--issuer', WIP, '--sign', TOOL, '--aud', authz.origin, '--claim', 'scope=all'])
      assert(res.code !== 0 && /scope/.test(res.stderr), res.stderr)
    })
    await check('Another tool of the same provider gets a token but reads nothing', async () => {
      const a = await tokenFor(await signFor('other-tool'))
      assert(a.status === 200, `${a.status} ${a.text}`)
      const r = await fetch(`${root}foafnaut/bookmarks/b1.ttl`, { headers: { authorization: `Bearer ${a.json.access_token}` } })
      assert(r.status === 403, `status ${r.status}`)
    })

    // 6. Revocation of this tool only.
    await check('The controller removes the grant: the same token gets 403', async () => {
      const d = await fetch(grant, { method: 'DELETE', headers: owner })
      assert(d.status === 204, `delete ${d.status}`)
      assert(await status('GET', 'foafnaut/bookmarks/b1.ttl') === 403, 'read')
      assert(await status('PUT', 'foafnaut/enrichment/qwen/b2.ttl', '<#b2> <#t> "x" .') === 403, 'write')
    })

    // 7. Workload tokens of GitHub Actions and Fly.io, as their shapes are documented.
    const now = nowSeconds()
    const ghClaims = {
      jti: randomUUID(), sub: 'repo:danbri/factoidal-core:ref:refs/heads/main', aud: authz.origin,
      ref: 'refs/heads/main', sha: '0'.repeat(40), repository: 'danbri/factoidal-core', repository_owner: 'danbri',
      run_id: '1', run_number: '1', run_attempt: '1', actor: 'danbri', workflow: 'ci', event_name: 'push',
      ref_type: 'branch', job_workflow_ref: 'danbri/factoidal-core/.github/workflows/ci.yml@refs/heads/main',
      iss: GH_ISS, nbf: now - 5, iat: now, exp: now + 300
    }
    const flyClaims = {
      app_id: '1', app_name: 'pod-enricher', aud: authz.origin, exp: now + 600, iat: now, nbf: now,
      image: 'registry.fly.io/pod-enricher:deployment-1', image_digest: 'sha256:' + '0'.repeat(64),
      iss: FLY_ISS, jti: randomUUID(), machine_id: '148e', machine_name: 'young-sun-1', machine_version: '01',
      org_id: '1', org_name: 'example-org', region: 'lhr', sub: 'example-org:pod-enricher:young-sun-1'
    }
    const ghToken = (typ, claims = ghClaims) => signRs256({ alg: 'RS256', typ, kid: 'gh-1' }, claims, gh)
    const flyToken = (typ, claims = flyClaims) => signRs256({ alg: 'RS256', typ, kid: 'fly-1' }, claims, fly)
    const asIdToken = (t) => postForm(`${authz.origin}/token`, exchangeForm({
      grant_type: TOKEN_EXCHANGE, resource: storage, subject_token_type: ID_TOKEN_TYPE, subject_token: t
    }))
    await check('GitHub Actions token shape as an OIDC subject token: refused (no azp)', async () => {
      const a = await asIdToken(ghToken('JWT'))
      assert(a.status === 400 && /azp/.test(a.json.error_description), `${a.status} ${a.text}`)
    })
    await check('Fly.io token shape as an OIDC subject token: refused (no azp)', async () => {
      const a = await asIdToken(flyToken('JWT'))
      assert(a.status === 400 && /azp/.test(a.json.error_description), `${a.status} ${a.text}`)
    })
    await check('Both shapes as WAG assertions: refused, the typ is JWT', async () => {
      for (const t of [ghToken('JWT'), flyToken('JWT')]) {
        const a = await tokenFor(t)
        assert(a.status === 400 && a.json.error === 'invalid_grant' && /typ/.test(a.json.error_description), `${a.status} ${a.text}`)
      }
    })
    await check('Fly.io shape: exp - iat of 600 s is the most a WAG assertion may have', async () => {
      const a = await tokenFor(flyToken('oauth-wag+jwt', { ...flyClaims, jti: randomUUID(), exp: now + 601 }))
      assert(a.status === 400 && /600/.test(a.json.error_description), `${a.status} ${a.text}`)
    })
    await xfail('GitHub Actions token (typ JWT) gives a token for the repository agent', ISSUE, async () => {
      const a = await tokenFor(ghToken('JWT', { ...ghClaims, jti: randomUUID() }))
      assert(a.status === 200, `${a.status} ${a.json.error_description}`)
    })
    await xfail('Fly.io token (typ JWT) gives a token for the app, whatever the machine', ISSUE, async () => {
      const a = await tokenFor(flyToken('JWT', { ...flyClaims, jti: randomUUID() }))
      assert(a.status === 200, `${a.status} ${a.json.error_description}`)
      assert(claimsOf(a.json.access_token).sub === agentUriOf(FLY_ISS, 'example-org:pod-enricher'), 'sub names the machine')
    })
    await check('With typ oauth-wag+jwt the same GitHub claims pass every other check', async () => {
      const a = await tokenFor(ghToken('oauth-wag+jwt', { ...ghClaims, jti: randomUUID() }))
      assert(a.status === 200, `${a.status} ${a.text}`)
      assert(claimsOf(a.json.access_token).sub === agentUriOf(GH_ISS, ghClaims.sub), claimsOf(a.json.access_token).sub)
    })
    await refused('a GitHub token of another repository (registration requires repository)', 'invalid_grant',
      ghToken('oauth-wag+jwt', { ...ghClaims, jti: randomUUID(), repository: 'someone/else' }))
  } finally {
    await stop(lws)
    await stop(authz)
    rmSync(base, { recursive: true, force: true })
  }
}

await main()
const total = passed + failed + xfailed + skipped
console.log(`wag pod: ${passed} pass, ${failed} fail, ${xfailed} xfail, ${skipped} skipped (out of ${total})`)
process.exitCode = failed === 0 && skipped === 0 ? 0 : 1
