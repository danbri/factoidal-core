// zipread.mjs: read a page snapshot ZIP (labs/demos/foafnaut/realpages/zip.ts format: stored or
// raw-deflate entries, no ZIP64) in Node. readSnapshot gives the manifest and a lookup that
// answers a URL as replay.ts does (fragment removed; then the query fields sorted).
import {readFileSync} from "node:fs";
import {inflateRawSync} from "node:zlib";

export function readZip(path) {
  const b = readFileSync(path), files = new Map();
  let end = b.length - 22;
  while (end >= 0 && b.readUInt32LE(end) !== 0x06054b50) end--;
  if (end < 0) throw new Error(`${path}: not a ZIP`);
  const count = b.readUInt16LE(end + 10);
  let p = b.readUInt32LE(end + 16);
  for (let i = 0; i < count; i++) {
    const method = b.readUInt16LE(p + 10), csize = b.readUInt32LE(p + 20);
    const nlen = b.readUInt16LE(p + 28), xlen = b.readUInt16LE(p + 30), clen = b.readUInt16LE(p + 32);
    const local = b.readUInt32LE(p + 42);
    const name = b.toString("utf8", p + 46, p + 46 + nlen);
    const start = local + 30 + b.readUInt16LE(local + 26) + b.readUInt16LE(local + 28);
    const raw = b.subarray(start, start + csize);
    files.set(name, method === 0 ? Buffer.from(raw) : inflateRawSync(raw));
    p += 46 + nlen + xlen + clen;
  }
  return files;
}

export function readSnapshot(path) {
  const files = readZip(path);
  const manifest = JSON.parse(files.get("manifest.json").toString("utf8"));
  const key = u => { try { const x = new URL(u); x.hash = ""; return x.href; } catch { return u; } };
  const loose = u => { try { const x = new URL(u); x.hash = ""; x.searchParams.sort(); return x.href; } catch { return u; } };
  const exact = new Map(), sorted = new Map();
  for (const e of manifest.entries) {
    if (!exact.has(key(e.url))) exact.set(key(e.url), e);
    if (!sorted.has(loose(e.url))) sorted.set(loose(e.url), e);
  }
  const lookup = url => {
    const e = exact.get(key(url)) ?? sorted.get(loose(url));
    if (!e) return undefined;
    return {...e, bytes: e.body ? files.get(e.body) : undefined};
  };
  return {manifest, files, lookup};
}
