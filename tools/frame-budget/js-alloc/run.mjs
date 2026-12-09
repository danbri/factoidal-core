// Run a canvas game page's script under Node with a stub DOM and a stub 2D context, with
// scripted taps (Space down each 1.5 s, up 300 ms later), and report (1) the heap
// allocations per second by kind and site (script made by instrument.mjs), (2) the number
// of canvas calls per frame by name, and (3) a hash of every canvas call and its arguments
// with Math.random seeded, so two versions of a page can be compared call for call.
// Usage: ZONE=<location hash> node run.mjs SCRIPT.js SITES.json SECONDS WARMUP_SECONDS
// Record: docs/designissues/2026-12-09-particle-rex-speed.md section 8.
import fs from "node:fs";
const [, , jsPath, sitesPath, secsArg, warmArg] = process.argv;
const SECS = +(secsArg || 120), WARM = +(warmArg || 10);
const src = fs.readFileSync(jsPath, "utf8");
const sites = JSON.parse(fs.readFileSync(sitesPath, "utf8"));
const cnt = new Float64Array(sites.length); let on = false;
globalThis.__A = (id, v) => { if (on) cnt[id]++; return v; };
const noop = () => {};
let H = 0, calls = 0, madeCanvases = 0;
const fmt = (v) => typeof v === "number" ? v.toPrecision(12) : typeof v === "object" ? "obj" : String(v);
const per = {}; function rec(k, a) { if (!globalThis.__rec) return; calls++; if (globalThis.__count) per[k] = (per[k] || 0) + 1; const s = k + "(" + a.map(fmt).join(",") + ")"; for (let i = 0; i < s.length; i++) H = (Math.imul(H, 31) + s.charCodeAt(i)) | 0; }
const grad = { addColorStop: noop };
function makeCtx(cv) {
  const st = {};
  const fns = {
    measureText: (s) => ({ width: String(s).length * 8 }),
    getImageData: (x, y, w, h) => ({ data: new Uint8ClampedArray(w * h * 4) }),
    createImageData: (w, h) => ({ data: new Uint8ClampedArray(w * h * 4) }),
    createLinearGradient: () => grad, createRadialGradient: () => grad, createPattern: () => ({}),
    isPointInPath: () => false, getTransform: () => ({ a: 1, b: 0, c: 0, d: 1, e: 0, f: 0 }),
    canvas: cv,
  };
  return new Proxy(st, { get(t, k) { if (k in fns) return fns[k]; if (k in t) return t[k]; return (...a) => rec(k, a); }, set(t, k, v) { rec("=" + String(k), [v]); t[k] = v; return true; } });
}
function makeCanvas() { const cv = { width: 300, height: 150, style: {}, addEventListener: noop, focus: noop, remove: noop, getBoundingClientRect: () => ({ left: 0, top: 0, width: 360, height: 800 }) }; const c = makeCtx(cv); cv.getContext = () => c; return cv; }
const listeners = {};
let rafQ = [];
let now = 0;
const g = globalThis;
const mainCanvas = makeCanvas();
const doc = {
  getElementById: () => mainCanvas, createElement: () => { if (on) madeCanvases++; return makeCanvas(); }, documentElement: { dataset: {} }, body: { appendChild: noop },
  hidden: false, fonts: { load: () => Promise.resolve() }, addEventListener: noop,
};
Object.assign(g, {
  document: doc, window: g, innerWidth: 360, innerHeight: 800, devicePixelRatio: 2,
  addEventListener: (t, f) => ((listeners[t] ||= []).push(f)),
  requestAnimationFrame: (f) => rafQ.push(f),
  matchMedia: () => ({ matches: false, addEventListener: noop }),
  getComputedStyle: () => ({ getPropertyValue: () => "" }),
  MutationObserver: class { observe() {} },
  localStorage: { getItem: () => null, setItem: noop },
  location: { hash: "#" + (process.env.ZONE || "") },
});
Object.defineProperty(g, "navigator", { value: {}, configurable: true });
Object.defineProperty(g, "performance", { value: { now: () => now }, configurable: true });
let seed = 12345;
Math.random = () => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed / 0x80000000; };
const fire = (t, e) => (listeners[t] || []).forEach((f) => f(e));
new Function(src)();
const step = (ms) => { now += ms; const q = rafQ; rafQ = []; for (const f of q) f(now); };
const ev = (code) => ({ code, repeat: false, preventDefault: noop });
let tapT = 0, down = false;
function play(secs) {
  for (let i = 0; i < secs * 60; i++) {
    tapT += 1000 / 60;
    if (!down && tapT >= 1500) { fire("keydown", ev("Space")); down = true; tapT = 0; }
    if (down && tapT >= 300) { fire("keyup", ev("Space")); down = false; }
    step(1000 / 60);
  }
}
globalThis.__rec = true;
play(WARM);
on = true;
globalThis.__count = 1; play(SECS);
on = false;
console.log(Object.entries(per).sort((a,b)=>b[1]-a[1]).map(([k,v])=>k+"="+(v/SECS/60).toFixed(1)).join(" "));
console.log("canvas calls", calls, "hash", H, "elements made in the window", madeCanvases);
const byKind = {}; let tot = 0;
sites.forEach((x, i) => { if (cnt[i]) { byKind[x.kind] = (byKind[x.kind] || 0) + cnt[i]; tot += cnt[i]; } });
console.log("allocations per second", (tot / SECS).toFixed(1));
console.log("by kind", Object.entries(byKind).sort((a, b) => b[1] - a[1]).map(([k, v]) => k + "=" + (v / SECS).toFixed(1)).join(" "));
const top = sites.map((x, i) => [cnt[i] / SECS, x]).filter((r) => r[0] > 0).sort((a, b) => b[0] - a[0]).slice(0, +(process.env.TOP || 45));
for (const [r, x] of top) console.log(r.toFixed(1).padStart(9), "line", x.line, x.kind);
