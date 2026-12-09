// A local Workload Identity Provider for the Workload Authorization Grant:
// the host of `wagIdp` (formal/lean4/Wasm/Ops/Wag.lean over
// L4Factoidal/Authz/WorkloadIdp.lean). Tracking:
// https://github.com/danbri/factoidal-core/issues/1590.
//
// EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC
// SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.
//
// This host carries the key file (DIR/wag-idp-keys.json, mode 0600, sealed
// with FACTOIDAL_LWS_KEY when it is set), the clock and random bytes. The
// engine makes the key, the registration and every assertion, and checks each
// assertion with the authorization server's own validation before it answers.

import { join, resolve } from 'node:path'
import { existsSync, readFileSync } from 'node:fs'
import { loadEngine } from '../bin/engine.mjs'
import { storageKeyText } from '../lws/persist.mjs'
import { writeKeyFile } from './server.mjs'

export const WAG_KEY_FILE = 'wag-idp-keys.json'
export const WAG_OPS = ['wagIdp']

function randomBase64 (size) {
  const bytes = new Uint8Array(size)
  globalThis.crypto.getRandomValues(bytes)
  return Buffer.from(bytes).toString('base64')
}

function nowSeconds () {
  return Math.floor(Date.now() / 1000)
}

export class WagHostError extends Error {
  constructor (message, envelope) {
    super(message)
    this.name = 'WagHostError'
    this.envelope = envelope
  }
}

function call (engine, opts) {
  const answer = engine.call('wagIdp', [JSON.stringify(opts)])
  if (answer === null || typeof answer !== 'object' || answer.ok !== true) {
    const why = answer !== null && typeof answer === 'object' ? answer.error : String(answer)
    throw new WagHostError(`wag-idp: ${why}`, answer)
  }
  return answer
}

function readKeys (dir) {
  const file = join(resolve(dir), WAG_KEY_FILE)
  if (!existsSync(file)) return null
  return JSON.parse(readFileSync(file, 'utf8'))
}

/** Open the provider in DIR: makes a key file when there is none. */
export async function openWorkloadIdp (options = {}) {
  const engine = options.engine !== undefined ? options.engine : await loadEngine()
  const dir = options.dir
  if (typeof dir !== 'string') throw new WagHostError('wag-idp: a directory is required')
  const issuer = options.issuer
  const key = storageKeyText(options.storageKey)
  const sealed = key === undefined ? {} : { storageKey: key }
  let keys = readKeys(dir)
  let created = false
  if (keys === null) {
    const made = call(engine, { action: 'keygen', entropy: randomBase64(64), nonce: randomBase64(12), now: nowSeconds(), ...sealed })
    keys = made.keys
    // Same writer as the authorization server's key file: mode 0600.
    writeKeyFile(dir, keys, WAG_KEY_FILE)
    created = true
  }
  return {
    created,
    issuer,
    /** The member of authz-serve's workloadIssuers for this provider. */
    registration (claims = {}) {
      return call(engine, { action: 'registration', keys, issuer, claims, now: nowSeconds(), ...sealed }).registration
    },
    /** One assertion for `sub`, for the authorization server `aud`. */
    sign ({ sub, aud, life, claims, now } = {}) {
      const opts = { action: 'sign', keys, issuer, sub, aud, now: now ?? nowSeconds(), random: randomBase64(80), ...sealed }
      if (life !== undefined) opts.life = life
      if (claims !== undefined) opts.claims = claims
      return call(engine, opts)
    }
  }
}
