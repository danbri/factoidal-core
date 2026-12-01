// The foafnaut launcher's choice of release (bin/foafnaut-releases.mjs) and its --update, --which and
// --list, against mocked GitHub replies: many pages of releases in no order, a branch build published
// last, the macOS lane's pointer present, stale or absent, the API limit, no network, a bad digest.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { appendFileSync, cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, readlinkSync, realpathSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { linkPages, mainReleases } from '../bin/foafnaut-releases.mjs';
import { list, parseArgs, update, which } from '../bin/foafnaut.mjs';

const here = fileURLToPath(new URL('.', import.meta.url));
const API = 'https://api.github.com/repos/danbri/factoidal-builds/releases?per_page=100&page=';
const POINTER = 'https://raw.githubusercontent.com/danbri/factoidal-builds/HEAD/latest/darwin-status.json';
const mac = (sha) => `build-${sha}-foafnaut-darwin-arm64`;
const dl = (tag, name) => `https://github.com/danbri/factoidal-builds/releases/download/${tag}/${name}`;
const sha = (c) => c.repeat(12);

// Main's history, newest first: commits 'e' (no macOS build), 'd', 'c', 'b', 'a'. 'f' is a branch build.
const AHEAD = { e: 0, d: 1, c: 2, b: 3, a: 4 };

/** A tarball holding foafnaut/foafnaut.app, as the release archive does. */
function archive() {
  const dir = mkdtempSync(join(tmpdir(), 'foafnaut-archive-'));
  mkdirSync(join(dir, 'foafnaut', 'foafnaut.app', 'Contents'), { recursive: true });
  writeFileSync(join(dir, 'foafnaut', 'foafnaut.app', 'Contents', 'Info.plist'), 'plist');
  spawnSync('tar', ['-czf', 'a.tar.gz', 'foafnaut'], { cwd: dir });
  const bytes = readFileSync(join(dir, 'a.tar.gz'));
  rmSync(dir, { recursive: true, force: true });
  return bytes;
}
const ARCHIVE = archive();
const digest = (b) => createHash('sha256').update(b).digest('hex');

/**
 * A fetch over 250 releases on 3 pages. The macOS builds of 'a' to 'd' are scattered, 'd' (the newest on
 * main) on the last page; the branch build 'f' is published last. Options change one thing each.
 */
function github({ pointer = mac(sha('b')), pointerSchema = 'mac_release', limited = false, offline = false, badDigest = false, compareLimited = false, seen = [] } = {}) {
  const releases = [];
  for (let i = 0; i < 246; i++) releases.push({ tag_name: `build-${i.toString(16).padStart(12, '0')}-web`, published_at: '2026-11-16T10:00:00Z' });
  const builds = { a: '2026-11-16T09:00:00Z', b: '2026-11-16T17:11:41Z', c: '2026-11-16T15:11:35Z', d: '2026-11-16T23:19:28Z', f: '2026-11-16T23:50:00Z' };
  releases.splice(3, 0, { tag_name: mac(sha('c')), published_at: builds.c });
  releases.splice(70, 0, { tag_name: mac(sha('f')), published_at: builds.f });
  releases.splice(120, 0, { tag_name: mac(sha('b')), published_at: builds.b }, { tag_name: mac(sha('a')), published_at: builds.a });
  releases.splice(230, 0, { tag_name: mac(sha('d')), published_at: builds.d });
  releases.push({ tag_name: mac('0123456789ab'), published_at: null, draft: true });
  const headers = (h = {}) => ({ get: (k) => h[k.toLowerCase()] ?? null });
  const reply = (body, status = 200, h) => ({ ok: status < 300, status, headers: headers(h), json: async () => body,
    arrayBuffer: async () => (body instanceof ArrayBuffer ? body : new TextEncoder().encode(JSON.stringify(body)).buffer) });
  return async (url) => {
    seen.push(url);
    if (offline) throw new TypeError('fetch failed', { cause: { code: 'ENOTFOUND' } });
    if (url === POINTER) {
      if (!pointer) return reply(null, 404);
      return reply({ schema: 'darwin-status/1', [pointerSchema]: { tag: pointer, sha: pointer.slice(6, 18).padEnd(40, '0'), published_at: builds[pointer[6]] } });
    }
    if (url.startsWith(API)) {
      if (limited) return reply({ message: 'API rate limit exceeded' }, 403, { 'x-ratelimit-remaining': '0' });
      const page = Number(url.slice(API.length));
      const last = '<https://api.github.com/repositories/1/releases?per_page=100&page=3>; rel="last"';
      const next = page < 3 ? `<https://api.github.com/repositories/1/releases?per_page=100&page=${page + 1}>; rel="next", ` : '';
      return reply(releases.slice((page - 1) * 100, page * 100), 200, { link: next + last });
    }
    const compare = /\/repos\/danbri\/factoidal-core\/compare\/([0-9a-f]{12})\.\.\.main$/.exec(url);
    if (compare) {
      if (compareLimited) return reply({ message: 'API rate limit exceeded' }, 403, { 'x-ratelimit-remaining': '0' });
      const c = compare[1][0];
      if (AHEAD[c] === undefined) return reply({ status: 'diverged', ahead_by: 9, behind_by: 2, base_commit: { sha: compare[1].padEnd(40, '9') } });
      return reply({ status: AHEAD[c] ? 'ahead' : 'identical', ahead_by: AHEAD[c], behind_by: 0,
        base_commit: { sha: compare[1].padEnd(40, '9'), commit: { committer: { date: `2026-11-16T0${4 - AHEAD[c]}:00:00Z` } } } });
    }
    const asset = /releases\/download\/(build-([0-9a-f]{12})-foafnaut-darwin-arm64)\/(.*)$/.exec(url);
    if (asset && asset[3] === 'build-info.json') {
      return reply({ source_commit: asset[2].padEnd(40, '9'), built_at: builds[asset[2][0]],
        artifacts: { 'foafnaut-darwin-arm64.tar.gz': { sha256: badDigest ? '0'.repeat(64) : digest(ARCHIVE), size: ARCHIVE.length } } });
    }
    if (asset && asset[3] === 'foafnaut-darwin-arm64.tar.gz') return reply(ARCHIVE.buffer.slice(ARCHIVE.byteOffset, ARCHIVE.byteOffset + ARCHIVE.length));
    return reply(null, 404);
  };
}

/** A FOAFNAUT_HOME with the given versions installed and `current` naming the first. */
function home(names = []) {
  const dir = mkdtempSync(join(tmpdir(), 'foafnaut-home-'));
  for (const n of names) {
    mkdirSync(join(dir, 'versions', n, 'foafnaut', 'foafnaut.app'), { recursive: true });
    writeFileSync(join(dir, 'versions', n, 'build-info.json'), JSON.stringify({ source_commit: n.padEnd(40, '9'), built_at: '2026-11-16T09:00:00Z' }));
  }
  if (names.length) symlinkSync(join('versions', names[0]), join(dir, 'current'));
  writeFileSync(join(dir, 'config.json'), JSON.stringify({ bleedingEdge: join(dir, 'no-local-build', 'foafnaut.app') }));
  return { FOAFNAUT_HOME: dir };
}
const lines = () => { const out = []; return { out, log: (s) => out.push(...s.split('\n')) }; };

test('Link headers name the next and last pages', () => {
  assert.deepEqual(linkPages('<https://x/r?per_page=100&page=2>; rel="next", <https://x/r?per_page=100&page=10>; rel="last"'), { next: 2, last: 10 });
  assert.deepEqual(linkPages(null), {});
});

test('the newest build of main is found on the last of 3 pages, and the later branch build is not taken', async () => {
  const seen = [];
  const { releases, notes } = await mainReleases({ fetchImpl: github({ seen }), env: {} });
  assert.equal(releases[0].tag, mac(sha('d')));
  assert.deepEqual(releases.map((r) => r.sha12[0]), ['d', 'c', 'b', 'a']);
  assert.equal(releases[0].aheadBy, 1);
  assert.equal(releases[0].committedAt, '2026-11-16T03:00:00Z');
  assert(notes.some((n) => n.startsWith(`${mac(sha('f'))}: not on main`)));
  for (const p of [1, 2, 3]) assert(seen.includes(API + p), `page ${p} read`);
  assert(!seen.some((u) => u.includes('0123456789ab')), 'drafts are not candidates');
});

test('a page GitHub refuses (HTTP 422 past 1000 results) is left out with a note; at most 10 pages are asked for', async () => {
  const base = github();
  const seen = [];
  const fetchImpl = async (url, o) => {
    seen.push(url);
    if (url === API + 1) {
      const r = await base(url, o);
      return { ...r, headers: { get: (k) => (k.toLowerCase() === 'link' ? '<https://x/r?per_page=100&page=2>; rel="next", <https://x/r?per_page=100&page=11>; rel="last"' : null) } };
    }
    if (url === API + 11) return { ok: false, status: 422, headers: { get: () => null }, json: async () => ({}) };
    return base(url, o);
  };
  const { releases, notes } = await mainReleases({ fetchImpl, env: {} });
  assert.equal(releases[0].tag, mac(sha('d')));
  assert(!seen.includes(API + 11), 'page 11 is not asked for');
  const refused = async (url, o) => (url === API + 3 ? { ok: false, status: 422, headers: { get: () => null }, json: async () => ({}) } : base(url, o));
  const partial = await mainReleases({ fetchImpl: refused, env: {} });
  assert(partial.notes.some((n) => /release list page 3: .*HTTP 422/.test(n)), partial.notes.join('\n'));
  assert.equal(partial.releases[0].tag, mac(sha('c')), 'the newest of the pages read and the pointer');
});

test('a first page of 100 alone (the old lookup) would have missed it', async () => {
  const fetchImpl = github();
  const first = await (await fetchImpl(API + 1)).json();
  assert(!first.some((r) => r.tag_name === mac(sha('d'))));
});

test('the pointer may be stale or absent, and either schema name is read', async () => {
  for (const options of [{ pointer: mac(sha('a')) }, { pointer: null }, { pointer: mac(sha('d')), pointerSchema: 'newest_release' }]) {
    const { releases } = await mainReleases({ fetchImpl: github(options), env: {} });
    assert.equal(releases[0].tag, mac(sha('d')), JSON.stringify(options));
  }
});

test('when the release list is refused, the pointer is used; with no pointer the limit is explained', async () => {
  const { releases, notes } = await mainReleases({ fetchImpl: github({ limited: true }), env: {} });
  assert.equal(releases[0].tag, mac(sha('b')));
  assert.match(notes[0], /API limit .* using the macOS lane's pointer alone/);
  await assert.rejects(mainReleases({ fetchImpl: github({ limited: true, pointer: null }), env: {} }), /API limit for this address is used up .* GITHUB_TOKEN/);
  const unchecked = await mainReleases({ fetchImpl: github({ compareLimited: true }), env: {} });
  assert.equal(unchecked.releases[0].tag, mac(sha('b')));
  assert.match(unchecked.notes[0], /pointer unchecked/);
});

test('a token is sent to the API only, when one is set', async () => {
  const sent = [];
  const base = github();
  await mainReleases({ fetchImpl: (url, o) => { sent.push([url, o?.headers?.authorization]); return base(url, o); }, env: { GITHUB_TOKEN: 't0k' } });
  for (const [url, auth] of sent) assert.equal(auth, url.startsWith('https://api.github.com/') ? 'Bearer t0k' : undefined, url);
});

test('--update installs the newest build of main, checks its digest and says what it replaced', async () => {
  const env = home([sha('c')]);
  const { out, log } = lines();
  const app = await update({ env, fetchImpl: github(), log });
  assert.equal(readlinkSync(join(env.FOAFNAUT_HOME, 'current')), join('versions', sha('d')));
  assert(app.endsWith(join('versions', sha('d'), 'foafnaut', 'foafnaut.app')));
  assert(out.some((l) => l.startsWith(`foafnaut: was ${sha('c')} (committed 2026-11-16 02:00Z`)), out.join('\n'));
  assert(out.some((l) => l.startsWith(`foafnaut: now ${sha('d')} (committed 2026-11-16 03:00Z, built 2026-11-16 23:19Z), from ${mac(sha('d'))}; main has 1 newer commits`)), out.join('\n'));
  const installed = JSON.parse(readFileSync(join(env.FOAFNAUT_HOME, 'versions', sha('d'), 'installed.json'), 'utf8'));
  assert.equal(installed.committedAt, '2026-11-16T03:00:00Z');
  // Again: nothing to do.
  const again = lines();
  await update({ env, fetchImpl: github(), log: again.log });
  assert(again.out.some((l) => l.startsWith(`foafnaut: already up to date: ${sha('d')}`)), again.out.join('\n'));
});

test('--update keeps an installed build that is newer on main than every release', async () => {
  const env = home([sha('e')]);
  const { out, log } = lines();
  await update({ env, fetchImpl: github(), log });
  assert.equal(readlinkSync(join(env.FOAFNAUT_HOME, 'current')), join('versions', sha('e')));
  assert(out.some((l) => /as new as or newer than the newest release .*kept it/.test(l)), out.join('\n'));
});

test('a digest mismatch, no network or no build changes nothing and says why', async () => {
  const env = home([sha('c')]);
  await assert.rejects(update({ env, fetchImpl: github({ badDigest: true }), log: () => {} }), /does not match its published digest .* nothing was changed/);
  assert.equal(readlinkSync(join(env.FOAFNAUT_HOME, 'current')), join('versions', sha('c')));
  assert(!existsSync(join(env.FOAFNAUT_HOME, 'versions', sha('d'))));
  await assert.rejects(update({ env, fetchImpl: github({ offline: true }), log: () => {} }), /can not reach .*ENOTFOUND.*network connection\. Nothing was changed/);
  const empty = async (url) => ({ ok: true, status: 200, headers: { get: () => null }, json: async () => (url.startsWith(API) ? [] : null) });
  await assert.rejects(update({ env, fetchImpl: empty, log: () => {} }), /no macOS build of main has been published yet/);
});

test('--which shows what runs, how far behind it is, and the local build; --list the installed builds', async () => {
  const env = home([sha('b'), sha('a')]);
  const which_ = lines();
  await which({ env, fetchImpl: github(), out: which_.log });
  const text = which_.out.join('\n');
  assert.match(text, new RegExp(`^runs: +.*versions/${sha('b')}/foafnaut/foafnaut.app$`, 'm'));
  assert.match(text, new RegExp(`^installed: +${sha('b')} \\(committed 2026-11-16 01:00Z, built 2026-11-16 09:00Z\\)$`, 'm'));
  assert.match(text, new RegExp(`^newest on main: ${sha('d')} .*published 2026-11-16 23:19Z\\n {4}2 commits newer than the installed build; foafnaut --deno --update installs it`, 'm'));
  assert.match(text, /^bleeding edge: +.*no-local-build\/foafnaut.app \(not found\)$/m);
  const offline = lines();
  await which({ env, fetchImpl: github({ offline: true }), out: offline.log });
  assert.match(offline.out.join('\n'), /^newest on main: could not check: can not reach/m);
  const list_ = lines();
  list({ env, out: list_.log });
  assert.deepEqual(list_.out.slice(0, 2).map((l) => l.slice(0, 14)).sort(), [`  ${sha('a')}`, `* ${sha('b')}`]);
});

test('options: --install-latest is --update with a note; picks that conflict are refused', () => {
  assert.equal(parseArgs(['--update']).action, 'update');
  const old = parseArgs(['--install-latest']);
  assert.equal(old.action, 'update');
  assert.match(old.notes[0], /now called --update/);
  assert.equal(parseArgs(['--latest', 'https://example.org/']).channel, 'latest');
  assert.equal(parseArgs(['https://example.org/']).channel, 'current');
  assert.throws(() => parseArgs(['--update', '--bleeding-edge']), /can not be used together/);
  assert.throws(() => parseArgs(['--latest', '--install-latest']), /can not be used together/);
  assert.throws(() => parseArgs(['--nope']), /unknown option --nope/);
});

test('Textnaut carries the same release lookup', () => {
  const textnaut = join(here, '..', '..', 'textnaut', 'lib', 'releases.mjs');
  if (!existsSync(textnaut)) return; // the installed package has no sibling
  assert.equal(readFileSync(textnaut, 'utf8'), readFileSync(join(here, '..', 'bin', 'foafnaut-releases.mjs'), 'utf8'));
});

const LAUNCHER = fileURLToPath(new URL('../bin/foafnaut.mjs', import.meta.url));

function desktopFixture(t, files, { platform = 'darwin', arch = 'arm64', native = true, status = 0 } = {}) {
  const root = realpathSync(mkdtempSync(join(tmpdir(), 'foafnaut-desktop-test-')));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const dir = join(root, 'extracted package');
  mkdirSync(dir);
  const log = join(root, 'launch-args');
  const setup = join(root, 'platform.mjs');
  writeFileSync(setup, [
    "import process from 'node:process';",
    "Object.defineProperty(process, 'platform', { value: " + JSON.stringify(platform) + " });",
    "Object.defineProperty(process, 'arch', { value: " + JSON.stringify(arch) + " });",
  ].join('\n'));
  for (const file of files) {
    const content = file === 'foafnaut'
      ? '#!/bin/sh\nprintf "%s\\n" "$@" > "$LAUNCH_ARGS"\nexit ' + status + '\n'
      : file + '\n';
    writeFileSync(join(dir, file), content, { mode: file === 'foafnaut' ? 0o755 : 0o644 });
  }
  const manifest = join(dir, 'SHA256SUMS');
  writeFileSync(manifest, files.map((file) =>
    digest(readFileSync(join(dir, file))) + '  ' + (native ? file : './' + file) + '\n').join(''));
  const env = {
    PATH: process.env.PATH, FOAFNAUT_HOME: root, LAUNCH_ARGS: log,
    [native ? 'FOAFNAUT_NATIVE_PACKAGE' : 'FOAFNAUT_DENO_PACKAGE']: dir,
  };
  const run = (...args) => spawnSync(process.execPath, ['--import', setup, LAUNCHER, ...args], {
    cwd: root, env, encoding: 'utf8',
  });
  return { dir, env, log, manifest, root, run, setup };
}

const NATIVE_FILES = ['foafnaut', 'foafnaut-native-desktop'];
const MAC_FILES = [...NATIVE_FILES, 'libweb-render.dylib', 'libnative-window.dylib'];
const LINUX_FILES = [...NATIVE_FILES, 'libweb-render.so', 'libnative-window.so'];

test('host options can override the platform default', () => {
  assert.equal(parseArgs([]).host, process.platform === 'darwin' ? 'native' : 'default');
  assert.equal(parseArgs(['--native']).host, 'native');
  assert.equal(parseArgs(['--deno', '--latest']).host, 'deno');
  assert.throws(() => parseArgs(['--native', '--deno']), /can not be used together/);
});

test('the macOS native entry verifies the extracted package and forwards an HTTPS URL', (t) => {
  const { env, log, run } = desktopFixture(t, MAC_FILES, { status: 7 });
  env.FOAFNAUT_APP = '/missing/deno.app';
  const result = run('--native', 'https://example.org/path?q=one&b=two');
  assert.equal(result.status, 7, result.stderr);
  assert.match(result.stderr, /starting native package/);
  assert.equal(readFileSync(log, 'utf8'), '--url\nhttps://example.org/path?q=one&b=two\n');
});

test('the native launcher can request the browser chrome explicitly', (t) => {
  const { log, run } = desktopFixture(t, MAC_FILES);
  const result = run('--native', '--browser', 'https://example.org/');
  assert.equal(result.status, 0, result.stderr);
  assert.equal(readFileSync(log, 'utf8'), '--browser\nhttps://example.org/\n');
  assert.throws(() => parseArgs(['--deno', '--browser', 'https://example.org/']), /needs --native/);
});

test('the Linux native entry reads config.json and uses the native file argument', (t) => {
  const { dir, env, log, root, run } = desktopFixture(t, LINUX_FILES, { platform: 'linux', arch: 'x64' });
  delete env.FOAFNAUT_NATIVE_PACKAGE;
  writeFileSync(join(root, 'config.json'), JSON.stringify({ nativePackage: dir }));
  writeFileSync(join(root, 'page #1.html'), '<p>capture arguments</p>');
  const result = run('--file', 'page #1.html', '--native');
  assert.equal(result.status, 0, result.stderr);
  assert.equal(readFileSync(log, 'utf8'), '--file\n' + join(root, 'page #1.html') + '\n');
  const unqualified = run('page #1.html');
  assert.equal(unqualified.status, 1, unqualified.stderr);
  assert.match(unqualified.stderr, /the Foafnaut app is for macOS only/);
  const which_ = run('--native', '--which');
  assert.equal(which_.status, 0, which_.stderr);
  assert.match(which_.stdout, /verified native package/);
});

test('selecting native reports a corrupt, incomplete, or missing package before executing it', (t) => {
  const { dir, env, log, manifest, run } = desktopFixture(t, MAC_FILES);
  const sums = readFileSync(manifest, 'utf8');
  writeFileSync(join(dir, 'libweb-render.dylib'), 'corrupt');
  let result = run('--native');
  assert.equal(result.status, 1);
  assert.match(result.stderr, /SHA-256 check failed for libweb-render.dylib/);
  writeFileSync(join(dir, 'libweb-render.dylib'), 'libweb-render.dylib\n');
  writeFileSync(manifest, sums.split('\n').filter((line) => !line.endsWith('  foafnaut')).join('\n'));
  result = run('--native');
  assert.equal(result.status, 1);
  assert.match(result.stderr, /does not cover foafnaut/);
  env.FOAFNAUT_NATIVE_PACKAGE = join(dir, 'missing');
  result = run('--native');
  assert.equal(result.status, 1);
  assert.match(result.stderr, /has no SHA256SUMS/);
  assert.equal(existsSync(log), false);
});

test('a manifest entry cannot escape the package through a symlink', (t) => {
  const { dir, log, manifest, root, run } = desktopFixture(t, MAC_FILES);
  const outside = join(root, 'outside');
  writeFileSync(outside, 'outside');
  symlinkSync(outside, join(dir, 'outside'));
  writeFileSync(manifest, readFileSync(manifest, 'utf8') + digest(Buffer.from('outside')) + '  outside\n');
  const result = run('--native');
  assert.equal(result.status, 1);
  assert.match(result.stderr, /checksum path leaves the package/);
  assert.equal(existsSync(log), false);
});

test('the Linux Deno entry uses the published Linux package layout and Deno arguments', (t) => {
  const { log, root, run } = desktopFixture(t, ['foafnaut', 'libnative-window.so', 'BUILD-INFO.json'],
    { platform: 'linux', arch: 'x64', native: false });
  writeFileSync(join(root, 'view.html'), '<p>view</p>');
  const result = run('--deno', 'view.html', '--follow-links');
  assert.equal(result.status, 0, result.stderr);
  assert.equal(readFileSync(log, 'utf8'), '--html\n' + join(root, 'view.html') + '\n--follow-links\n');
});

test('explicit macOS Deno still uses open and Deno page arguments', (t) => {
  const { dir, env, log, root, run } = desktopFixture(t, MAC_FILES);
  const app = join(dir, 'Installed Foafnaut.app');
  mkdirSync(app);
  writeFileSync(join(root, 'open'), '#!/bin/sh\nprintf "%s\\n" "$@" > "$LAUNCH_ARGS"\n', { mode: 0o755 });
  env.FOAFNAUT_APP = app;
  env.PATH = root + ':' + env.PATH;
  const expected = '-n\n-W\n' + app + '\n--args\n--url\nhttps://example.org/\n';
  const result = run('--deno', 'https://example.org/');
  assert.equal(result.status, 0, result.stderr);
  assert.equal(readFileSync(log, 'utf8'), expected);
});

/** A local archive and simulated public GitHub endpoints for the selected native platform. */
function nativeReleaseFixture(t, platform) {
  const macOS = platform === 'darwin';
  const set = macOS ? 'foafnaut-native-darwin-arm64' : 'foafnaut-native-linux-x86_64';
  const fixture = desktopFixture(t, macOS ? MAC_FILES : LINUX_FILES, { platform, arch: macOS ? 'arm64' : 'x64' });
  const { dir, env, root, setup } = fixture;
  const routes = join(root, 'routes.json');
  const current = join(root, 'native-releases', set, 'current');
  const requests = join(root, 'requests');
  const legacy = join(root, 'current');
  symlinkSync('versions/' + sha('a'), legacy);
  delete env.FOAFNAUT_NATIVE_PACKAGE;
  appendFileSync(setup, `
import { appendFileSync, readFileSync } from 'node:fs';
const routes = JSON.parse(readFileSync(${JSON.stringify(routes)}, 'utf8'));
globalThis.fetch = async (url) => {
  appendFileSync(${JSON.stringify(requests)}, url + '\\n');
  const { status, json, bytes } = routes[url] || { status: 404 };
  if (status === 'offline') throw new TypeError('offline');
  return new Response(bytes ? Buffer.from(bytes, 'base64') : JSON.stringify(json ?? null), { status: status ?? 200 });
};
`);

  const tag = (commit) => `build-${sha(commit)}-${set}`;
  const full = (commit) => commit.repeat(40);
  const date = '2026-11-29T12:00:00Z';
  const archiveName = set + '.tar.gz';
  function mock({ commits = ['d', 'f'], pointer, badDigest = false, hostCommit, sourceCommit, compareError = false, listError = false } = {}) {
    const replies = {};
    const releasePath = `https://raw.githubusercontent.com/danbri/factoidal-builds/HEAD/latest/${set}.json`;
    if (pointer) replies[releasePath] = { json: { set, tag: tag(pointer), source_commit: full(pointer), source_ref: 'main', published_at: date } };
    replies[API + 1] = listError ? { status: 'offline' } : { json: commits.map((commit) =>
      ({ tag_name: tag(commit), published_at: commit === 'f' ? '2026-11-30T12:00:00Z' : date })) };
    for (const c of ['b', 'd', 'f']) {
      const compare = (sha_) => 'https://api.github.com/repos/danbri/factoidal-core/compare/' + sha_ + '...main';
      const comparison = { status: c === 'f' ? 'diverged' : 'ahead', ahead_by: c === 'b' ? 3 : 1,
        behind_by: c === 'f' ? 2 : 0, base_commit: { sha: full(c) } };
      const result = compareError ? { status: 503 } : { json: comparison };
      replies[compare(sha(c))] = result;
      replies[compare(full(c))] = result;
    }
    for (const c of new Set([...commits, ...(pointer ? [pointer] : [])])) {
      const staging = mkdtempSync(join(root, 'archive-'));
      const packageDir = join(staging, set);
      cpSync(dir, packageDir, { recursive: true });
      const sourceFiles = {
        'host-source-commit.txt': full(hostCommit ?? c) + '\n',
        'engine-source-commit.txt': full(c) + '\n',
      };
      for (const [file, content] of Object.entries(sourceFiles)) {
        writeFileSync(join(packageDir, file), content);
        appendFileSync(join(packageDir, 'SHA256SUMS'), `${digest(content)}  ${file}\n`);
      }
      const tar = spawnSync('tar', ['-czf', archiveName, set], { cwd: staging, encoding: 'utf8' });
      assert.equal(tar.status, 0, tar.stderr);
      const archive = readFileSync(join(staging, archiveName));
      replies[dl(tag(c), 'build-info.json')] = { json: { set, source_commit: full(sourceCommit ?? c), built_at: date,
        artifacts: { [archiveName]: { sha256: badDigest ? '0'.repeat(64) : digest(archive), size: archive.length } } } };
      replies[dl(tag(c), archiveName)] = { bytes: archive.toString('base64') };
    }
    writeFileSync(routes, JSON.stringify(replies));
    writeFileSync(requests, '');
  }
  mock();
  return { ...fixture, current, legacy, mock, requests, set, tag };
}

for (const platform of ['darwin', 'linux']) {
  test(`the ${platform} CLI updates from verified releases and runs the installed native package offline`, (t) => {
    const { current, legacy, log, mock, requests, run, set, tag } = nativeReleaseFixture(t, platform);
    const updateCommand = platform === 'darwin' ? 'foafnaut --update' : 'foafnaut --native --update';
    let result = run('--native');
    assert.equal(result.status, 1, result.stderr);
    assert(result.stderr.includes(`Run ${updateCommand}.`));
    result = run('--native', '--update');
    assert.equal(result.status, 0, result.stderr);
    assert.match(readlinkSync(current), /^versions\/d{12}-/);
    assert.equal(readlinkSync(legacy), 'versions/' + sha('a'));
    assert(!readFileSync(requests, 'utf8').includes('/download/' + tag('f')));
    mock({ commits: ['b'] });
    result = run('--native', '--update');
    assert.equal(result.status, 0, result.stderr);
    assert.match(readlinkSync(current), /^versions\/d{12}-/);
    assert(!readFileSync(requests, 'utf8').includes('/download/'));

    mock({ commits: [], listError: true });
    result = run('--native', '--which');
    assert.equal(result.status, 0, result.stderr);
    assert(result.stdout.includes(join(dirname(current), readlinkSync(current), set)));
    result = run('--native', '--browser', 'https://example.org/');
    assert.equal(result.status, 0, result.stderr);
    assert.equal(readFileSync(log, 'utf8'), '--browser\nhttps://example.org/\n');
    assert.equal(readFileSync(requests, 'utf8'), '');
    result = run('--native', '--latest', 'https://example.net/');
    assert.equal(result.status, 0, result.stderr);
    assert.match(result.stderr, /could not update/);
    assert.equal(readFileSync(log, 'utf8'), '--url\nhttps://example.net/\n');
  });
}

test('macOS defaults to the verified native browser even with an installed Deno app and old preview', (t) => {
  const { current, dir, env, legacy, log, mock, requests, root, run, set } = nativeReleaseFixture(t, 'darwin');
  const app = join(root, readlinkSync(legacy), 'foafnaut', 'foafnaut.app');
  mkdirSync(app, { recursive: true });
  const local = join(root, 'native');
  cpSync(dir, local, { recursive: true });
  const bin = join(root, 'bin');
  mkdirSync(bin);
  writeFileSync(join(bin, 'open'), '#!/bin/sh\nprintf "%s\\n" "$@" > "$LAUNCH_ARGS"\n', { mode: 0o755 });
  env.PATH = bin + ':' + env.PATH;
  env.FOAFNAUT_APP = app;

  let result = run();
  assert.equal(result.status, 1, result.stderr);
  assert.match(result.stderr, /no native release is installed\. Run foafnaut --update\./);
  assert(!existsSync(log));
  assert.equal(readFileSync(requests, 'utf8'), '');

  result = run('--update');
  assert.equal(result.status, 0, result.stderr);
  assert.match(readlinkSync(current), /^versions\/d{12}-/);
  const installed = join(dirname(current), readlinkSync(current), set);
  mock({ commits: [], listError: true });
  result = run();
  assert.equal(result.status, 0, result.stderr);
  assert.equal(readFileSync(log, 'utf8'), '\n');
  result = run('https://example.org/');
  assert.equal(result.status, 0, result.stderr);
  assert.equal(readFileSync(log, 'utf8'), '--browser\nhttps://example.org/\n');
  writeFileSync(join(root, 'local page.html'), '<p>open a file</p>');
  result = run('--file', 'local page.html');
  assert.equal(result.status, 0, result.stderr);
  assert.equal(readFileSync(log, 'utf8'), '--file\n' + join(root, 'local page.html') + '\n');
  result = run('--which');
  assert.equal(result.status, 0, result.stderr);
  assert(result.stdout.includes(installed));
  result = run('--list');
  assert.equal(result.status, 0, result.stderr);
  assert.match(result.stdout, /^\* d{12}/m);
  result = run('--version');
  assert.equal(result.status, 0, result.stderr);
  assert.equal(readFileSync(log, 'utf8'), '--version\n');
  assert.equal(readFileSync(requests, 'utf8'), '');

  result = run('--latest', 'https://example.net/');
  assert.equal(result.status, 0, result.stderr);
  assert.match(result.stderr, /could not update/);
  assert.equal(readFileSync(log, 'utf8'), '--browser\nhttps://example.net/\n');

  const buildInfo = join(dirname(installed), 'build-info.json');
  const originalInfo = readFileSync(buildInfo, 'utf8');
  writeFileSync(buildInfo, JSON.stringify({ source_commit: 'invalid' }));
  result = run('--which');
  assert.equal(result.status, 1, result.stderr);
  assert.match(result.stderr, /no valid release source commit\. Run foafnaut --update\./);
  writeFileSync(buildInfo, originalInfo);

  writeFileSync(join(installed, 'libweb-render.dylib'), 'wrong digest');
  result = run('--which');
  assert.equal(result.status, 1, result.stderr);
  assert.match(result.stderr, /SHA-256 check failed/);
  assert.equal(readFileSync(log, 'utf8'), '--browser\nhttps://example.net/\n');

  result = run('--deno', 'https://example.com/');
  assert.equal(result.status, 0, result.stderr);
  assert.match(result.stderr, /from FOAFNAUT_APP/);
  assert.equal(readFileSync(log, 'utf8'), '-n\n-W\n' + app + '\n--args\n--url\nhttps://example.com/\n');
  result = run('--native', '--which');
  assert.equal(result.status, 0, result.stderr);
  assert(result.stdout.includes(local));
});

test('Mac bleeding edge selects its own verified local native package', (t) => {
  const { dir, env, log, root, run } = desktopFixture(t, MAC_FILES);
  delete env.FOAFNAUT_NATIVE_PACKAGE;
  let result = run('--bleeding-edge');
  assert.equal(result.status, 1, result.stderr);
  assert.match(result.stderr, /no native dev package at .*native-dev\/current/);
  const dev = join(root, 'native-dev');
  mkdirSync(dev);
  symlinkSync(dir, join(dev, 'current'));
  result = run('--bleeding-edge', '--which');
  assert.equal(result.status, 0, result.stderr);
  assert.match(result.stdout, /verified native package at .*native-dev\/current/);
  assert(!existsSync(log));
  result = run('--bleeding-edge', 'https://example.org/');
  assert.equal(result.status, 0, result.stderr);
  assert.equal(readFileSync(log, 'utf8'), '--browser\nhttps://example.org/\n');
  result = run('--bleeding-edge', '--version');
  assert.equal(result.status, 0, result.stderr);
  assert.equal(readFileSync(log, 'utf8'), '--version\n');
  result = run('--which');
  assert.equal(result.status, 1, result.stderr);
  assert.match(result.stderr, /no native release is installed/);
  result = run('--wasm-engine');
  assert.equal(result.status, 1, result.stderr);
  assert.match(result.stderr, /--wasm-engine requires --deno/);
});

test('native latest can bootstrap from its release pointer, with independent ancestry checks', (t) => {
  const { current, mock, run, log } = nativeReleaseFixture(t, 'darwin');
  mock({ commits: [], pointer: 'd', listError: true, compareError: true });
  let result = run('--native', '--latest');
  assert.equal(result.status, 1);
  assert.match(result.stderr, /comparing .* with main: HTTP 503/);
  assert(!existsSync(current));
  mock({ commits: [], pointer: 'f', listError: true });
  result = run('--native', '--latest');
  assert.equal(result.status, 1);
  assert.match(result.stderr, /has been published yet/);
  mock({ commits: [], pointer: 'd', listError: true });
  result = run('--native', '--latest', 'https://example.org/');
  assert.equal(result.status, 0, result.stderr);
  assert.match(readlinkSync(current), /^versions\/d{12}-/);
  assert.equal(readFileSync(log, 'utf8'), '--url\nhttps://example.org/\n');
});

test('a native update with bad release metadata, bytes or provenance preserves the installed build', (t) => {
  const { current, mock, run } = nativeReleaseFixture(t, 'darwin');
  mock({ commits: ['b'] });
  let result = run('--native', '--update');
  assert.equal(result.status, 0, result.stderr);
  const before = readlinkSync(current);
  for (const [options, message] of [
    [{ sourceCommit: 'b' }, /does not match the release set and main commit/],
    [{ badDigest: true }, /does not match its published digest or size/],
    [{ hostCommit: 'b' }, /host-source-commit.txt does not match release source/],
  ]) {
    mock({ commits: ['d'], ...options });
    result = run('--native', '--update');
    assert.equal(result.status, 1, result.stderr);
    assert.match(result.stderr, message);
    assert.equal(readlinkSync(current), before);
  }
  mock({ commits: ['d'] });
  result = run('--native', '--update');
  assert.equal(result.status, 0, result.stderr);
  assert.match(readlinkSync(current), /^versions\/d{12}-/);
});

test('native latest honours an explicit extracted package and native update manages releases alongside it', (t) => {
  const { current, dir, env, mock, requests, run } = nativeReleaseFixture(t, 'darwin');
  env.FOAFNAUT_NATIVE_PACKAGE = dir;
  let result = run('--native', '--update');
  assert.equal(result.status, 0, result.stderr);
  assert(existsSync(current));
  mock({ commits: [], listError: true });
  result = run('--native', '--latest');
  assert.equal(result.status, 0, result.stderr);
  assert(result.stderr.includes('using the extracted native package at ' + dir));
  assert.equal(readFileSync(requests, 'utf8'), '');
});
