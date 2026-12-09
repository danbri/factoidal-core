// chrome-capture.mjs: the Chromium producer of a reference capture for tools/layout-diff.py.
//
//   node tools/layout-diff/chrome-capture.mjs --pages tools/layout-diff/pages.json \
//     --snapshots DIR --out CAPTURE_DIR [--only id,id] [--variants phone-t100,desktop-t100]
//     [--no-hinting]
//
// For each page of the manifest and each variant, Chromium (Playwright's build; no install)
// loads the page with every request answered from the page's snapshot ZIP (realpages format;
// a URL that is not in the snapshot gets 404, nothing goes to the network), waits for the load
// and 1.5 s of quiet (at most 20 s), then writes the capture format of CAPTURE.md:
//   CAPTURE_DIR/<page>/<variant>/screenshot.png  (the viewport, device px = CSS px * scale)
//   CAPTURE_DIR/<page>/<variant>/boxes.json      (boxes.js, plus renderer, viewport, scale, text)
// Fonts: Chromium runs with a fontconfig file that lists only third_party/fonts, with
// sans-serif = Noto Sans, serif = Liberation Serif, monospace = Liberation Mono: the faces the
// Foafnaut engine uses (reftest-render.ts, serif_font.ts).
// Text size (variant field `text`, percent): the style `html{-webkit-text-size-adjust:N%;
// text-size-adjust:N%}` added before the page's own sheets. Chromium honours it only with mobile
// emulation (isMobile), so text sizes other than 100 are run on mobile variants only; that is the
// property Safari's text size control sets on iOS.
import {createRequire} from "node:module";
const {chromium} = createRequire(import.meta.url)(process.env.PLAYWRIGHT_MODULE ?? "/opt/node-tools/node_modules/playwright");
import {mkdirSync, readFileSync, writeFileSync} from "node:fs";
import {dirname, join, resolve} from "node:path";
import {fileURLToPath, pathToFileURL} from "node:url";
import {readSnapshot} from "./zipread.mjs";

const HERE = dirname(fileURLToPath(import.meta.url)), ROOT = resolve(HERE, "../..");
const args = process.argv.slice(2), opt = (n, d) => { const i = args.indexOf(n); return i < 0 ? d : args[i + 1]; };
const manifest = JSON.parse(readFileSync(opt("--pages", join(HERE, "pages.json")), "utf8"));
const snapDir = opt("--snapshots"), outDir = opt("--out");
if (!snapDir || !outDir) { console.error("--snapshots DIR and --out DIR are required"); process.exit(2); }
const only = opt("--only")?.split(","), wanted = opt("--variants")?.split(",");
const BOXES = readFileSync(join(HERE, "boxes.js"), "utf8");
const IPHONE_UA = "Mozilla/5.0 (iPhone; CPU iPhone OS 18_0 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/18.0 Mobile/15E148 Safari/604.1";

mkdirSync(outDir, {recursive: true});
const fontsConf = join(resolve(outDir), "fonts.conf");
// --no-hinting (opt-in): font hinting off in the fontconfig file. With hinting (the default here),
// Chromium on Linux rounds each glyph advance to a whole pixel: 44 "i" of Noto Sans at 20 px are
// 220 px wide, not 227.05 (0.258 em each); Latin lines are 2 to 4% narrower than the font's
// advances. Chrome on macOS and Foafnaut use the unrounded advances. Measured 2026-12-09
// (https://github.com/danbri/factoidal-core/issues/1570). The switch --font-render-hinting=none
// does not change this; the fontconfig setting does.
const noHinting = args.includes("--no-hinting") ? `
<match target="font"><edit name="hinting" mode="assign"><bool>false</bool></edit><edit name="hintstyle" mode="assign"><const>hintnone</const></edit><edit name="autohint" mode="assign"><bool>false</bool></edit></match>` : "";
writeFileSync(fontsConf, `<?xml version="1.0"?><!DOCTYPE fontconfig SYSTEM "fonts.dtd"><fontconfig>
<dir>${join(ROOT, "third_party/fonts")}</dir><cachedir>${join(resolve(outDir), ".fontcache")}</cachedir>
<alias><family>sans-serif</family><prefer><family>Noto Sans</family></prefer></alias>
<alias><family>serif</family><prefer><family>Liberation Serif</family></prefer></alias>
<alias><family>monospace</family><prefer><family>Liberation Mono</family></prefer></alias>
<match target="pattern"><test qual="all" name="family" compare="not_eq"><string>sans-serif</string></test>
<edit name="family" mode="append_last"><string>Noto Sans</string></edit></match>${noHinting}
</fontconfig>`);

const browser = await chromium.launch({env: {...process.env, FONTCONFIG_FILE: fontsConf}});
let failures = 0;
for (const page of manifest.pages) {
  if (only && !only.includes(page.id)) continue;
  // A snapshot page is answered from its ZIP; a file page (in this tree) is loaded from disk.
  let snap;
  if (page.snapshot) try { snap = readSnapshot(join(snapDir, page.snapshot)); } catch (e) { console.error(`${page.id}: ${e.message}`); failures++; continue; }
  const target = page.snapshot ? page.url : pathToFileURL(resolve(ROOT, page.file)).href;
  for (const v of manifest.variants) {
    if (wanted && !wanted.includes(v.name)) continue;
    if (page.variants && !page.variants.includes(v.name)) continue;
    const dir = join(outDir, page.id, v.name);
    mkdirSync(dir, {recursive: true});
    const t0 = Date.now();
    const ctx = await browser.newContext({viewport: {width: v.width, height: v.height}, deviceScaleFactor: v.scale,
      isMobile: !!v.mobile, hasTouch: !!v.mobile, ...(v.mobile ? {userAgent: IPHONE_UA} : {}), serviceWorkers: "block",
      javaScriptEnabled: !args.includes("--no-scripts")});
    let hits = 0, misses = 0;
    if (snap) await ctx.route("**/*", async route => {
      const url = route.request().url();
      if (url.startsWith("data:") || url.startsWith("blob:")) return route.continue();
      const e = snap.lookup(url);
      if (!e) { misses++; return route.fulfill({status: 404, body: "not in the snapshot"}); }
      hits++;
      const headers = Object.fromEntries(e.headers.filter(([k]) => !/^(content-encoding|content-length|transfer-encoding|set-cookie)$/i.test(k)));
      return route.fulfill({status: e.status, headers, body: e.bytes ?? Buffer.alloc(0)});
    });
    if (v.text && v.text !== 100) {
      const css = `html{-webkit-text-size-adjust:${v.text}% !important;text-size-adjust:${v.text}% !important}`;
      await ctx.addInitScript(css => { const add = () => { const s = document.createElement("style"); s.textContent = css;
        (document.head || document.documentElement).prepend(s); }; if (document.documentElement) add(); else document.addEventListener("readystatechange", add, {once: true}); }, css);
    }
    const p = await ctx.newPage();
    let error;
    try {
      await p.goto(target, {waitUntil: "load", timeout: 30000});
      await p.waitForLoadState("networkidle", {timeout: 20000}).catch(() => {});
      await p.waitForTimeout(1500);
      // With --no-scripts the page's scripts do not run; Playwright's evaluate still runs boxes.js.
      const boxes = JSON.parse(await p.evaluate(BOXES));
      await p.evaluate(() => window.scrollTo(0, 0));
      await p.screenshot({path: join(dir, "screenshot.png"), fullPage: false});
      writeFileSync(join(dir, "boxes.json"), JSON.stringify({renderer: `chromium ${browser.version()}`, page: page.id, url: page.url,
        variant: v.name, viewport: {width: v.width, height: v.height}, scale: v.scale, text: v.text ?? 100,
        textMethod: v.text && v.text !== 100 ? "-webkit-text-size-adjust (mobile emulation)" : "none",
        replay: {hits, misses}, ms: Date.now() - t0, ...boxes}));
    } catch (e) { error = String(e.message ?? e).slice(0, 300); failures++; }
    console.log(JSON.stringify({page: page.id, variant: v.name, ms: Date.now() - t0, hits, misses, ...(error ? {error} : {})}));
    await ctx.close();
  }
}
await browser.close();
process.exit(failures ? 1 : 0);
