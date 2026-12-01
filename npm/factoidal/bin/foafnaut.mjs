#!/usr/bin/env node
// foafnaut: start the Foafnaut web browser in its own window.
// Managed BubbleWrap packages are under $FOAFNAUT_HOME/native-releases/<set>.
//
// Modes (owner, 2026-11-16: the old ones were confusing):
//   foafnaut                 the installed build (current), with no network use
//   foafnaut --update        install the newest build of main and make it current (--install-latest)
//   foafnaut --latest        --update, then run it
//   foafnaut --bleeding-edge your local build
//   foafnaut --which/--list  what runs, what is installed, what is newest
import { spawn, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { createReadStream, existsSync, lstatSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, readlinkSync, realpathSync, renameSync, rmSync, statSync, symlinkSync, writeFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { basename, isAbsolute, join, relative, resolve, sep } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { ReleaseError, assetUrl, mainReleases } from './foafnaut-releases.mjs';

const HELP = `foafnaut: the Foafnaut web browser

  foafnaut [PAGE]                  open the installed BubbleWrap browser
  foafnaut --update                install and select the newest published build of main
  foafnaut --latest [PAGE]         update, then open the browser
  foafnaut --bleeding-edge [PAGE]  open the local Apple Silicon development build
  foafnaut --which                 verify and print the selected package
  foafnaut --list                  list installed builds (* is the one that runs)
  foafnaut --version               print the selected build's version and commit

Supported platforms are Apple Silicon macOS and Linux x86-64. PAGE can be
an HTTP(S) URL or an HTML file.
Use --detach to return once the browser starts.

FOAFNAUT_HOME defaults to ~/.foafnaut. FOAFNAUT_NATIVE_PACKAGE or config.json
"nativePackage" selects an extracted native package. The Apple Silicon
development package defaults to ~/.foafnaut/native-dev/current. Set
"nativeBleedingEdge" in config.json to select a different development package.
--update always manages published releases.

EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.
`;

/** A message for the terminal; main() prints it and exits 1. */
class LaunchError extends Error {}
const fail = (message) => { throw new LaunchError(message); };

const home = (env = process.env) => env.FOAFNAUT_HOME || join(homedir(), '.foafnaut');
function config(env) {
  const path = join(home(env), 'config.json');
  if (!existsSync(path)) return {};
  try { return JSON.parse(readFileSync(path, 'utf8')); } catch (error) { fail(`${path}: ${error.message}`); }
}
const readJson = (path) => { try { return JSON.parse(readFileSync(path, 'utf8')); } catch { return undefined; } };
const when = (iso) => (iso ? iso.replace('T', ' ').replace(/:\d\d(\.\d+)?Z$/, 'Z') : 'unknown');
const short = (sha) => (sha ?? '').slice(0, 12);
const describe = (v) => {
  const facts = [v.committedAt && `committed ${when(v.committedAt)}`, v.builtAt && `built ${when(v.builtAt)}`].filter(Boolean);
  return `${short(v.commit)}${facts.length ? ` (${facts.join(', ')})` : ''}`;
};
async function download(fetchImpl, url) {
  let reply;
  try { reply = await fetchImpl(url, { headers: { 'user-agent': 'foafnaut' }, redirect: 'follow' }); } catch (error) {
    fail(`can not download ${url} (${error.cause?.code ?? error.message}); check the network connection`);
  }
  if (!reply.ok) fail(`${url}: HTTP ${reply.status}`);
  return Buffer.from(await reply.arrayBuffer());
}

function pageArgs(page) {
  if (page === undefined) return [];
  if (/^https?:\/\//i.test(page)) return ['--browser', page];
  // file:///abs/path is a URL; file:name.html has no // and is relative to here.
  if (/^file:\/\//i.test(page)) page = fileURLToPath(page);
  else if (/^file:/i.test(page)) page = decodeURIComponent(page.slice(5));
  const path = resolve(page);
  if (!existsSync(path)) fail(`no such file: ${page}`);
  return ['--file', path];
}

/** Parse launcher options before resolving any installed package. */
export function parseArgs(argv, channel = 'current') {
  const split = argv.indexOf('--');
  const options = split < 0 ? argv : argv.slice(0, split);
  const r = { channel, action: 'run', page: undefined, verbose: false, detach: false, extra: split < 0 ? [] : argv.slice(split + 1), notes: [] };
  let browser = false;
  const setPage = (value) => { if (r.page !== undefined) fail('give one page'); if (value === undefined) fail('a page option needs a value'); r.page = value; };
  // Each of these picks the build or the action; two of them together have no one meaning.
  const picks = options.filter((a) => ['--latest', '--bleeding-edge', '--update', '--install-latest', '--list'].includes(a));
  if (new Set(picks).size > 1) fail(`${picks.join(' and ')} can not be used together; see --help`);
  for (let i = 0; i < options.length; i++) {
    const arg = options[i];
    if (arg === '--help' || arg === '-h') return { ...r, action: 'help' };
    if (arg === '--native') continue; // Obsolete spelling for the sole desktop host.
    if (arg === '--latest') r.channel = 'latest';
    else if (arg === '--bleeding-edge') r.channel = 'bleeding-edge';
    else if (arg === '--update') r.action = 'update';
    else if (arg === '--install-latest') { r.action = 'update'; r.notes.push('--install-latest is now called --update; it does the same'); }
    else if (arg === '--list') r.action = 'list';
    else if (arg === '--which') r.action = 'which';
    else if (arg === '--version') r.action = 'version';
    else if (arg === '--verbose' || arg === '-v') r.verbose = true;
    else if (arg === '--detach') r.detach = true;
    else if (arg === '--browser' || arg.startsWith('--browser=')) {
      browser = true;
      setPage(arg === '--browser' ? options[++i] : arg.slice('--browser='.length));
    }
    else if (arg === '--url' || arg === '--html') setPage(options[++i]);
    else if (arg.startsWith('--url=') || arg.startsWith('--html=')) setPage(arg.slice(arg.indexOf('=') + 1));
    else if (arg === '--file') setPage(options[++i]);
    else if (arg.startsWith('--file=')) setPage(arg.slice('--file='.length));
    else if (arg.startsWith('-')) fail(`unknown option ${arg}; see --help`);
    else setPage(arg);
  }
  if (browser && !/^https?:\/\//i.test(r.page)) fail('--browser needs an HTTP(S) URL');
  return r;
}

const MAC_NATIVE_FILES = ['foafnaut', 'foafnaut-native-desktop', 'libweb-render.dylib', 'libnative-window.dylib'];
const LINUX_NATIVE_FILES = ['foafnaut', 'foafnaut-native-desktop', 'libweb-render.so', 'libnative-window.so'];

async function checkDesktopPackage(dir, required) {
  const manifest = join(dir, 'SHA256SUMS');
  if (!existsSync(manifest)) fail(`${dir} has no SHA256SUMS; select the extracted Foafnaut CI package or release directory`);
  try {
    const root = realpathSync(dir);
    const checked = new Set();
    const digests = new Map();
    for (const line of readFileSync(manifest, 'utf8').trimEnd().split('\n')) {
      const entry = /^([0-9a-f]{64}) [ *](.+)$/i.exec(line);
      if (!entry) fail(`invalid checksum entry in ${manifest}`);
      const [, expected, name] = entry;
      const member = relative(root, resolve(root, name));
      if (isAbsolute(name) || !member || member === '..' || member.startsWith(`..${sep}`) || checked.has(member)) {
        fail(`invalid checksum path in ${manifest}: ${name}`);
      }
      const file = realpathSync(join(root, member));
      const resolved = relative(root, file);
      if (isAbsolute(resolved) || resolved === '..' || resolved.startsWith(`..${sep}`) || !statSync(file).isFile()) {
        fail(`checksum path leaves the package or is not a file: ${name}`);
      }
      if (!digests.has(file)) {
        const hash = createHash('sha256');
        for await (const bytes of createReadStream(file)) hash.update(bytes);
        digests.set(file, hash.digest('hex'));
      }
      if (digests.get(file) !== expected.toLowerCase()) fail(`SHA-256 check failed for ${name}`);
      checked.add(member);
    }
    for (const name of required) {
      if (!checked.has(name)) fail(`${manifest} does not cover ${name}`);
    }
  } catch (error) {
    if (error instanceof LaunchError) throw error;
    fail(`cannot verify ${dir}: ${error.message}`);
  }
}

const NATIVE_SOURCE_FILES = ['host-source-commit.txt', 'engine-source-commit.txt'];
const isFullCommit = (commit) => typeof commit === 'string' && /^[0-9a-f]{40}$/.test(commit);

function nativeRelease(env) {
  const { platform, arch } = process;
  const target = platform === 'darwin' && arch === 'arm64' ? 'native-darwin-arm64'
    : platform === 'linux' && arch === 'x64' ? 'native-linux-x86_64' : undefined;
  if (!target) fail(`the native package is unavailable on ${platform}/${arch}`);
  const set = `foafnaut-${target}`;
  const updateCommand = 'foafnaut --update';
  return { target, set, archive: `${set}.tar.gz`, root: join(home(env), 'native-releases', set), updateCommand,
    files: platform === 'darwin' ? MAC_NATIVE_FILES : LINUX_NATIVE_FILES };
}

const NATIVE_VERSION_DIR = /^[0-9a-f]{12}-[a-zA-Z0-9]{6}$/;

function nativeVersion(lane, name) {
  const dir = join(lane.root, 'versions', name);
  const info = readJson(join(dir, 'build-info.json'));
  const commit = info?.source_commit;
  return {
    name: join('versions', name),
    commit: isFullCommit(commit) && commit.startsWith(name.slice(0, 12)) ? commit : undefined,
    builtAt: typeof info?.built_at === 'string' ? info.built_at : undefined,
    package: join(dir, lane.set),
  };
}

function nativeCurrent(lane) {
  const link = join(lane.root, 'current');
  let name;
  try { name = readlinkSync(link); } catch (error) {
    if (error.code === 'ENOENT') return undefined;
    fail(`cannot read the native release link ${link}: ${error.message}`);
  }
  const prefix = 'versions/';
  const version = name.slice(prefix.length);
  if (!name.startsWith(prefix) || !NATIVE_VERSION_DIR.test(version)) fail(`invalid native release link ${link}: ${name}`);
  return nativeVersion(lane, version);
}

async function checkNativeRelease(lane, current) {
  if (!current.commit) fail(`${current.package} has no valid release source commit. Run ${lane.updateCommand}.`);
  await checkDesktopPackage(current.package, [...lane.files, ...NATIVE_SOURCE_FILES]);
  for (const name of NATIVE_SOURCE_FILES) {
    const sha = readFileSync(join(current.package, name), 'utf8').trim();
    if (sha !== current.commit) fail(`${current.package}: ${name} does not match release source ${current.commit}`);
  }
}

async function installNativeRelease(lane, release, before, fetchImpl, log) {
  const infoBytes = await download(fetchImpl, assetUrl(release.tag, 'build-info.json'));
  let info;
  try { info = JSON.parse(infoBytes.toString('utf8')); } catch {
    fail(`${release.tag}: invalid build-info.json; nothing was changed`);
  }
  if (info?.set !== lane.set || !isFullCommit(info.source_commit) ||
    !info.source_commit.startsWith(release.sha12) || info.source_commit !== release.commit) {
    fail(`${release.tag}: build-info.json does not match the release set and main commit; nothing was changed`);
  }
  const artifact = info.artifacts?.[lane.archive];
  if (!/^[0-9a-f]{64}$/.test(artifact?.sha256)) {
    fail(`${release.tag}: its build-info.json has no valid digest for ${lane.archive}; nothing was changed`);
  }
  log(`foafnaut: downloading ${release.tag}`);
  const archive = await download(fetchImpl, assetUrl(release.tag, lane.archive));
  const actual = createHash('sha256').update(archive).digest('hex');
  if (actual !== artifact.sha256 || (artifact.size !== undefined && archive.length !== artifact.size)) {
    fail(`${release.tag}: the archive does not match its published digest or size; nothing was changed`);
  }

  const versions = join(lane.root, 'versions');
  mkdirSync(versions, { recursive: true });
  const dir = mkdtempSync(join(versions, `${release.sha12}-`));
  let active = false;
  try {
    const path = join(dir, lane.archive);
    writeFileSync(path, archive);
    const unpack = spawnSync('tar', ['-xzf', lane.archive], { cwd: dir, stdio: 'inherit' });
    if (unpack.status !== 0) fail(`${release.tag}: tar could not unpack the archive; nothing was changed`);
    rmSync(path);
    const children = readdirSync(dir);
    if (children.length !== 1 || children[0] !== lane.set || !lstatSync(join(dir, lane.set)).isDirectory()) {
      fail(`${release.tag}: the archive must contain just the ${lane.set} directory; nothing was changed`);
    }
    const current = { package: join(dir, lane.set), commit: info.source_commit };
    await checkNativeRelease(lane, current);
    writeFileSync(join(dir, 'build-info.json'), infoBytes);
    if (nativeCurrent(lane)?.name !== before?.name) fail(`the installed native release changed during the update. Run ${lane.updateCommand} again.`);
    const next = join(dir, 'next-current');
    symlinkSync(join('versions', basename(dir)), next);
    renameSync(next, join(lane.root, 'current'));
    active = true;
    return current.package;
  } finally {
    if (!active) rmSync(dir, { recursive: true, force: true });
  }
}

async function updateNative({ env = process.env, fetchImpl = globalThis.fetch, log = (s) => console.error(s), verbose = false } = {}) {
  const lane = nativeRelease(env);
  const before = nativeCurrent(lane);
  log(`foafnaut: looking for the newest ${lane.set} build of main ...`);
  let found;
  try {
    found = await mainReleases({ target: lane.target, currentSha: before?.commit, env, fetchImpl });
  } catch (error) {
    if (error instanceof ReleaseError) fail(`${error.message}. Nothing was changed.`);
    throw error;
  }
  if (verbose) for (const note of found.notes) log(`foafnaut: ${note}`);
  const newest = found.releases[0];
  if (!newest) fail(`no ${lane.set} build of main has been published yet. Nothing was changed.`);
  if (!isFullCommit(newest.commit) || !newest.commit.startsWith(newest.sha12)) {
    fail(`${newest.tag}: could not verify its full main commit. Nothing was changed.`);
  }
  // A separately checked installed commit prevents a downgrade.
  if (before?.commit && before.commit !== newest.commit && !found.current) {
    fail('could not compare the installed native commit with main. Nothing was changed.');
  }
  if (before?.commit === newest.commit ||
    (found.current?.onBranch && found.current.aheadBy <= newest.aheadBy)) {
    try {
      await checkNativeRelease(lane, before);
      log(`foafnaut: keeping native release ${short(before.commit)}`);
      return before.package;
    } catch (error) {
      if (before.commit !== newest.commit || !(error instanceof LaunchError)) throw error;
      log(`foafnaut: repairing native release ${short(before.commit)} (${error.message})`);
    }
  }
  const dir = await installNativeRelease(lane, newest, before, fetchImpl, log);
  log(`foafnaut: native release ${short(newest.commit)} installed at ${dir}`);
  return dir;
}

function nativeOverride(r, env, cfg) {
  if (r.channel === 'bleeding-edge') {
    return env.FOAFNAUT_NATIVE_PACKAGE || cfg.nativeBleedingEdge || cfg.nativePackage || join(home(env), 'native-dev', 'current');
  }
  return env.FOAFNAUT_NATIVE_PACKAGE || cfg.nativePackage;
}

function listNativeReleases(lane, override) {
  const current = nativeCurrent(lane);
  const versions = join(lane.root, 'versions');
  const installed = existsSync(versions) ? readdirSync(versions)
    .filter((name) => NATIVE_VERSION_DIR.test(name))
    .map((name) => nativeVersion(lane, name))
    .filter((release) => release.commit)
    .sort((a, b) => (b.builtAt ?? '').localeCompare(a.builtAt ?? '')) : [];
  if (override) console.log(`* ${resolve(override)} (extracted native package)`);
  if (!installed.length) console.log(`no managed native releases installed (${lane.updateCommand} installs one)`);
  for (const release of installed) {
    console.log(`${!override && current?.name === release.name ? '*' : ' '} ${describe(release)}`);
  }
}

async function chooseNativePackage(r, env, override, lane) {
  if (override) {
    const dir = resolve(override);
    if (r.channel === 'bleeding-edge' && !existsSync(dir)) fail(`no native dev package at ${dir}`);
    if (r.channel === 'latest' || r.channel === 'bleeding-edge') console.error(`foafnaut: using the extracted native package at ${dir}`);
    await checkDesktopPackage(dir, lane.files);
    return dir;
  }
  if (r.channel === 'latest') {
    try { return await updateNative({ env, verbose: r.verbose }); } catch (error) {
      if (!(error instanceof LaunchError) || !nativeCurrent(lane)) throw error;
      console.error(`foafnaut: could not update: ${error.message}\nfoafnaut: checking the installed native release`);
    }
  }
  const current = nativeCurrent(lane);
  if (!current) fail(`no native release is installed. Run ${lane.updateCommand}.`);
  await checkNativeRelease(lane, current);
  return current.package;
}

async function runDesktopPackage(r, env) {
  const lane = nativeRelease(env);
  if (r.action === 'update') {
    await updateNative({ env, verbose: r.verbose });
    return;
  }
  if (r.channel === 'bleeding-edge' && process.platform !== 'darwin') {
    fail('--bleeding-edge is available on Apple Silicon');
  }
  const override = nativeOverride(r, env, config(env));
  if (r.action === 'list') {
    listNativeReleases(lane, override);
    return;
  }
  const dir = await chooseNativePackage(r, env, override, lane);
  const program = join(dir, 'foafnaut');
  if (r.action === 'which') {
    console.log(`foafnaut: verified native package at ${dir}`);
    return;
  }
  const args = r.action === 'version' ? ['--version'] :
    [...pageArgs(r.page), ...r.extra];
  if (r.action === 'run') console.error(`foafnaut: starting native package at ${dir}`);
  if (r.detach && r.action === 'run') {
    const child = spawn(program, args, { env, detached: true, stdio: 'ignore' });
    await new Promise((done, reject) => {
      child.once('spawn', done);
      child.once('error', reject);
    }).catch((error) => fail(`unable to start ${program}: ${error.message}`));
    child.unref();
    return;
  }
  const run = spawnSync(program, args, { env, stdio: 'inherit' });
  if (run.error) fail(`unable to start ${program}: ${run.error.message}`);
  process.exitCode = run.status ?? 1;
}

export async function main(argv, channel = 'current', env = process.env) {
  try {
    const r = parseArgs(argv, channel);
    if (r.action === 'help') { process.stdout.write(HELP); return; }
    for (const n of r.notes) console.error(`foafnaut: ${n}`);
    await runDesktopPackage(r, env);
  } catch (error) {
    if (!(error instanceof LaunchError || error instanceof ReleaseError)) throw error;
    console.error(`foafnaut: ${error.message}`);
    process.exitCode = 1;
  }
}

if (import.meta.url === pathToFileURL(realpathSync(process.argv[1])).href) await main(process.argv.slice(2));
