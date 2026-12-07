// snapshot.mjs: record a page snapshot in the realpages ZIP format (manifest.json + bodies/NNNN,
// as labs/demos/foafnaut/realpages/snapshot.ts writes and replay.ts reads) with Playwright's
// Chromium, for a machine with no Chrome at the path snapshot.ts expects. Snapshots are not
// committed to core (skills/realpages-survey): record the URL and the ZIP's SHA-256 in
// tools/layout-diff/pages.json instead.
//
//   node tools/layout-diff/snapshot.mjs --url URL --out FILE.zip [--viewport 390x844] [--mobile]
//
// Kept: every response Chromium received while it loaded the page (redirect hops included),
// until 2 s of quiet (at most 30 s), then after a scroll to the end and back. Set-Cookie and
// the transfer header fields are dropped. Bodies are the decoded bytes.
import {createRequire} from "node:module";
const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_MODULE ?? "/opt/node-tools/node_modules/playwright");
import {execFileSync} from "node:child_process";
import {mkdtempSync, mkdirSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join, resolve} from "node:path";

const args = process.argv.slice(2), opt = (n, d) => { const i = args.indexOf(n); return i < 0 ? d : args[i + 1]; };
const url = opt("--url"), out = opt("--out");
if (!url || !out) { console.error("--url URL --out FILE.zip"); process.exit(2); }
const [w, h] = opt("--viewport", "1280x800").split("x").map(Number), mobile = args.includes("--mobile");
const IPHONE_UA = "Mozilla/5.0 (iPhone; CPU iPhone OS 18_0 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/18.0 Mobile/15E148 Safari/604.1";
const browser = await chromium.launch();
const ctx = await browser.newContext({viewport: {width: w, height: h}, isMobile: mobile, ...(mobile ? {userAgent: IPHONE_UA} : {})});
const page = await ctx.newPage();
const entries = [], pending = [];
const tmp = mkdtempSync(join(tmpdir(), "layout-snap-")); mkdirSync(join(tmp, "bodies"));
let n = 0;
page.on("response", r => pending.push((async () => {
  const headers = Object.entries(await r.allHeaders()).filter(([k]) => !/^(set-cookie|content-encoding|content-length|transfer-encoding)$/i.test(k));
  const e = {url: r.url(), status: r.status(), statusText: r.statusText(), headers, source: "chromium"};
  const ip = r.request().redirectedFrom() ? undefined : (await r.serverAddr().catch(() => null))?.ipAddress;
  // The address of a proxy (loopback or private) is not the server's: replay.ts would resolve the
  // name to it and the engine refuses special-purpose addresses. Kept only when public.
  if (ip && !/^(127\.|10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.|::1$|\[?::1\]?$|fc|fd|fe80)/i.test(ip)) e.remote_ip = ip;
  if (r.status() < 300 || r.status() >= 400) {
    const body = await r.body().catch(() => null);
    if (body && body.length) { const name = `bodies/${String(++n).padStart(4, "0")}`; writeFileSync(join(tmp, name), body); e.body = name; e.bytes = body.length; }
  }
  entries.push(e);
})()));
await page.goto(url, {waitUntil: "load", timeout: 45000});
await page.waitForLoadState("networkidle", {timeout: 30000}).catch(() => {});
await page.evaluate(() => window.scrollTo(0, document.documentElement.scrollHeight));
await page.waitForTimeout(2000);
await page.evaluate(() => window.scrollTo(0, 0));
await page.waitForTimeout(500);
await Promise.all(pending);
// Where no public server address was seen (a proxy), the address the name resolves to now, so
// that replay.ts resolves each name to a public address.
const {lookup} = await import("node:dns/promises"), addrs = new Map();
for (const e of entries) {
  if (e.remote_ip) continue;
  const host = new URL(e.url).hostname;
  if (!addrs.has(host)) addrs.set(host, (await lookup(host, {family: 4}).catch(() => null))?.address);
  if (addrs.get(host)) e.remote_ip = addrs.get(host);
}
// The document first, as replay.ts takes the first entry for a URL.
entries.sort((a, b) => (a.url === url ? -1 : 0) - (b.url === url ? -1 : 0));
writeFileSync(join(tmp, "manifest.json"), JSON.stringify({url, fetched: new Date().toISOString(), tool: "tools/layout-diff/snapshot.mjs",
  viewport: `${w}x${h}`, mobile, entries, skipped: []}, null, 1));
await browser.close();
execFileSync("python3", ["-I", "-c", `import os,sys,zipfile
src,dst=sys.argv[1],sys.argv[2]
with zipfile.ZipFile(dst,"w",zipfile.ZIP_DEFLATED) as z:
  for root,_,files in os.walk(src):
    for f in sorted(files):
      p=os.path.join(root,f); z.write(p,os.path.relpath(p,src))`, tmp, resolve(out)]);
console.log(JSON.stringify({url, out, responses: entries.length}));
