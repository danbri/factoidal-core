/-
L4Factoidal.PageCanvas.Gpu: the kept draws of a canvas (`Record.lean`) as the words that the
host's GPU draws, and the shader that draws them (issue
https://github.com/danbri/factoidal-core/issues/1502; contract 9.12 of
docs/designissues/2026-12-03-gpu-compositor-layers.md).

Lean decides every value: the quad of each op, its coverage rule, paint, alpha, clip rectangle and
blend; the host runs one render pass into the canvas texture, one draw of 6 vertices for each op
with the blend that the op names, and does not read the values.

Words of one op (`opWords`, little-endian `u32` or `f32`):
 0 kind (0 edges, 1 rectangle), 1 blend (`Op.gpuBlend?`), 2 rule (0 nonzero, 1 even-odd),
 3 first edge, 4 edge count, 5 paint (0 colour, 1 linear, 2 radial, 3 image), 6 image id,
 7 flags (1 smooth, 2 clamp to edge, 4 repeat x, 8 repeat y), 8-11 the quad (whole pixels),
 12-15 the clip rectangle, 16 alpha, 17-20 the colour (premultiplied), 21-26 the matrix from
 device pixels to the paint's space (`a b c d e f`), 27-33 the gradient values, 34 the first
 gradient table entry, 35-38 the image part (`x y w h`), 40-43 the rectangle `x0 y0 x1 y1`.
An edge is 5 `f32`: `x0 y0 x1 y1 dir` (`Raster.Edge`). A gradient table is `gradientTable`
entries of 4 `f32` (premultiplied).
-/
import L4Factoidal.PageCanvas.Canvas

namespace L4Factoidal.PageCanvas.Gpu
open L4Factoidal.PageCanvas

def opWords : Nat := 48

@[inline] def pushU32 (b : ByteArray) (w : UInt32) : ByteArray :=
  (((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8

@[inline] def pushF (b : ByteArray) (x : Float) : ByteArray := pushU32 b x.toFloat32.toBits

/-- The id of an image for the host (never 0): a hash of its key, or of its bytes and size when it
has no key (a canvas, an `ImageBitmap`, a colour glyph). -/
def imageId (key : String) (img : Bitmap) : UInt32 :=
  let h : UInt64 := if key == "" then mixHash (hash img.data) (mixHash (hash img.width) (hash img.height)) else hash key
  let v := (h ^^^ (h >>> 32)).toUInt32 &&& 0x7fffffff
  if v == 0 then 1 else v

/-- The words of the draws of a canvas for one frame. -/
structure Draws where
  count : Nat := 0
  ops : ByteArray := .empty
  edges : ByteArray := .empty
  edgeCount : Nat := 0
  tables : ByteArray := .empty
  tableCount : Nat := 0
  /-- The images the ops name, by id (premultiplied RGBA). -/
  images : Array (UInt32 × Bitmap) := #[]

/-- The paint words 5-7, 17-38 of an op: its kind, image and flags, colour, matrix, gradient
values, table and image part; `none` when it paints nothing (a transform with no inverse). -/
structure PaintWords where
  kind : Nat := 0
  image : UInt32 := 0
  flags : Nat := 0
  color : Px := Px.zero
  inv : Matrix := {}
  grad : Array Float := #[]
  table : Nat := 0
  crop : Nat × Nat × Nat × Nat := (0, 0, 0, 0)

def pushTable (d : Draws) (table : Array Px) : Draws × Nat := Id.run do
  let mut t := d.tables
  for p in table do t := pushF (pushF (pushF (pushF t p.r) p.g) p.b) p.a
  ({ d with tables := t, tableCount := d.tableCount + table.size }, d.tableCount)

def addImage (d : Draws) (id : UInt32) (img : Bitmap) : Draws :=
  if d.images.any (·.1 == id) then d else { d with images := d.images.push (id, img) }

def paintOf (d : Draws) : GPaint → Draws × Option PaintWords
  | .ready r key => match r with
    | .solid p => (d, some { color := p })
    | .blank => (d, some { color := Px.zero })
    | .linear inv x0 y0 dx dy len2 table =>
      let (d, t) := pushTable d table
      (d, some { kind := 1, inv := inv, grad := #[x0, y0, dx, dy, len2], table := t })
    | .radial inv x0 y0 r0 cdx cdy dr a table =>
      let (d, t) := pushTable d table
      (d, some { kind := 2, inv := inv, grad := #[x0, y0, r0, cdx, cdy, dr, a], table := t })
    | .pattern inv p smooth =>
      let id := imageId key p.image
      let fl : Nat := (if smooth then 1 else 0) + (if p.clampEdge then 2 else 0) + (if p.repetition.x then 4 else 0) +
        (if p.repetition.y then 8 else 0)
      let pw : PaintWords := { kind := 3, image := id, inv := inv, flags := fl, crop := (0, 0, p.image.width, p.image.height) }
      (addImage d id p.image, some pw)
    | _ => (d, none)
  | .image key img x y w h toUser ctm smooth =>
    match (ctm.mul toUser).inverse? with
    | none => (d, none)
    | some inv =>
      if w == 0 || h == 0 then (d, none) else
      let id := imageId key img
      let pw : PaintWords := { kind := 3, image := id, inv := inv, flags := (if smooth then 1 else 0) + 2, crop := (x, y, w, h) }
      (addImage d id img, some pw)

/-- `a ∩ b` of boxes as `x0 y0 x1 y1` floats. -/
def quadOf (W H : Nat) (b : Box) (clip : Option (Float × Float × Float × Float)) : Float × Float × Float × Float :=
  let (x0, y0, x1, y1) := (nf b.x, nf b.y, nf (b.x + b.w), nf (b.y + b.h))
  match clip with
  | none => (x0, y0, x1, y1)
  | some (cx0, cy0, cx1, cy1) =>
    let c := boxOf W H cx0 cy0 cx1 cy1
    (max x0 (nf c.x), max y0 (nf c.y), min x1 (nf (c.x + c.w)), min y1 (nf (c.y + c.h)))

/-- One op's words, edges, tables and images added to `d`; an op with no pixel adds nothing. The
reference form: the words pushed from lists. `addOp` gives the same bytes. -/
def addOpRef (W H : Nat) (d : Draws) (g : GOp) : Draws := Id.run do
  let (kind, es, rule, rect, paint, alpha, op, clips) := match g with
    | .edges es rule paint alpha op _ clips => (0, es, rule, (0.0, 0.0, 0.0, 0.0), paint, alpha, op, clips)
    | .rect x0 y0 x1 y1 paint alpha op _ clips => (1, #[], .nonzero, (x0, y0, x1, y1), paint, alpha, op, clips)
    | _ => (2, #[], .nonzero, (0.0, 0.0, 0.0, 0.0), .ready .blank "", 0.0, .sourceOver, #[])
  if kind == 2 then return d
  let some blend := Op.gpuBlend? op | return d
  let some clip := clipRect? clips | return d
  let box := if kind == 0 then edgeBox W H es else
    let (x0, y0, x1, y1) := rect
    boxOf W H x0 y0 x1 y1
  let (qx0, qy0, qx1, qy1) := quadOf W H box clip
  if !(qx1 > qx0) || !(qy1 > qy0) then return d
  let (d, pw) := paintOf d paint
  let some pw := pw | return d
  let (cx0, cy0, cx1, cy1) := clip.getD (-1.0e9, -1.0e9, 1.0e9, 1.0e9)
  let first := d.edgeCount
  let mut edges := d.edges
  for e in es do
    edges := pushF (pushF (pushF (pushF (pushF edges e.x0) e.y0) e.x1) e.y1) (if e.dir > 0 then 1.0 else -1.0)
  let mut b := d.ops
  for w in [kind, blend, if rule == .nonzero then 0 else 1, first, es.size, pw.kind] do b := pushU32 b w.toUInt32
  b := pushU32 b pw.image
  b := pushU32 b pw.flags.toUInt32
  for x in [qx0, qy0, qx1, qy1, cx0, cy0, cx1, cy1, alpha, pw.color.r, pw.color.g, pw.color.b, pw.color.a,
            pw.inv.a, pw.inv.b, pw.inv.c, pw.inv.d, pw.inv.e, pw.inv.f] do b := pushF b x
  for i in [0:7] do b := pushF b (pw.grad.getD i 0)
  b := pushU32 b pw.table.toUInt32
  let (ix, iy, iw, ih) := pw.crop
  for w in [ix, iy, iw, ih, 0] do b := pushU32 b w.toUInt32
  let (rx0, ry0, rx1, ry1) := rect
  for x in [rx0, ry0, rx1, ry1, 0.0, 0.0, 0.0, 0.0] do b := pushF b x
  return { d with ops := b, edges, edgeCount := first + es.size, count := d.count + 1 }

/-- `addOpRef` with each word pushed by its own call: no list of boxed numbers for each op. In
Particle Rex (about 318 ops a frame) the lists were about 64 heap objects an op (issue
https://github.com/danbri/factoidal-core/issues/1561). Same bytes as `addOpRef` (`#guard`s in
`PageCanvas/Tests.lean`). -/
def addOp (W H : Nat) (d : Draws) (g : GOp) : Draws := Id.run do
  let (kind, es, rule, rect, paint, alpha, op, clips) := match g with
    | .edges es rule paint alpha op _ clips => (0, es, rule, (0.0, 0.0, 0.0, 0.0), paint, alpha, op, clips)
    | .rect x0 y0 x1 y1 paint alpha op _ clips => (1, #[], .nonzero, (x0, y0, x1, y1), paint, alpha, op, clips)
    | _ => (2, #[], .nonzero, (0.0, 0.0, 0.0, 0.0), .ready .blank "", 0.0, .sourceOver, #[])
  if kind == 2 then return d
  let some blend := Op.gpuBlend? op | return d
  let some clip := clipRect? clips | return d
  let box := if kind == 0 then edgeBox W H es else
    let (x0, y0, x1, y1) := rect
    boxOf W H x0 y0 x1 y1
  let (qx0, qy0, qx1, qy1) := quadOf W H box clip
  if !(qx1 > qx0) || !(qy1 > qy0) then return d
  let (d, pw) := paintOf d paint
  let some pw := pw | return d
  let (cx0, cy0, cx1, cy1) := clip.getD (-1.0e9, -1.0e9, 1.0e9, 1.0e9)
  let first := d.edgeCount
  let mut edges := d.edges
  for e in es do
    edges := pushF (pushF (pushF (pushF (pushF edges e.x0) e.y0) e.x1) e.y1) (if e.dir > 0 then 1.0 else -1.0)
  let b := d.ops
  let b := pushU32 b kind.toUInt32
  let b := pushU32 b blend.toUInt32
  let b := pushU32 b (if rule == .nonzero then 0 else 1)
  let b := pushU32 b first.toUInt32
  let b := pushU32 b es.size.toUInt32
  let b := pushU32 b pw.kind.toUInt32
  let b := pushU32 b pw.image
  let b := pushU32 b pw.flags.toUInt32
  let b := pushF (pushF (pushF (pushF b qx0) qy0) qx1) qy1
  let b := pushF (pushF (pushF (pushF b cx0) cy0) cx1) cy1
  let b := pushF b alpha
  let b := pushF (pushF (pushF (pushF b pw.color.r) pw.color.g) pw.color.b) pw.color.a
  let b := pushF (pushF (pushF (pushF (pushF (pushF b pw.inv.a) pw.inv.b) pw.inv.c) pw.inv.d) pw.inv.e) pw.inv.f
  let g := pw.grad
  let b := pushF (pushF (pushF (pushF b (g.getD 0 0)) (g.getD 1 0)) (g.getD 2 0)) (g.getD 3 0)
  let b := pushF (pushF (pushF b (g.getD 4 0)) (g.getD 5 0)) (g.getD 6 0)
  let b := pushU32 b pw.table.toUInt32
  let (ix, iy, iw, ih) := pw.crop
  let b := pushU32 (pushU32 (pushU32 (pushU32 (pushU32 b ix.toUInt32) iy.toUInt32) iw.toUInt32) ih.toUInt32) 0
  let (rx0, ry0, rx1, ry1) := rect
  let b := pushF (pushF (pushF (pushF b rx0) ry0) rx1) ry1
  let b := pushF (pushF (pushF (pushF b 0.0) 0.0) 0.0) 0.0
  return { d with ops := b, edges, edgeCount := first + es.size, count := d.count + 1 }

/-- The words of ops `from ..` of a log (`.base` and `.clear` add nothing: the host takes the
bitmap or clears the texture for them). -/
def encode (W H : Nat) (log : Array GOp) (start : Nat) : Draws :=
  (log.extract start log.size).foldl (addOp W H) {}

theorem pushU32_size (b : ByteArray) (w : UInt32) : (pushU32 b w).size = b.size + 4 := by
  simp [pushU32, ByteArray.size_push]

/-- What the host does with a canvas texture in one frame, from the canvas's log and whether the
host holds its texture (`held`): the bitmap to write first (`.base` at the op where drawing
starts), a clear (`.clear` there, or a new texture with no bitmap), then the ops. A host that
holds the texture starts at `logSent`; a host with no texture starts at the first op. -/
def plan (c : Canvas) (held : Bool) : Option ByteArray × Bool × Draws :=
  let start := if held then min c.logSent c.log.size else 0
  if start == 0 && !c.log.isEmpty then
    match c.log[0]! with
    | .base => (some c.bitmap, false, encode c.width c.height c.log 1)
    | .clear => (none, true, encode c.width c.height c.log 1)
    | _ => (none, true, encode c.width c.height c.log 0)
  else if !held then (some c.bitmap, false, {})
  else (none, false, encode c.width c.height c.log start)

/-- The shader of the canvas ops (WGSL). Coverage as `Raster.scanRow` computes it: 16 sample
rows per pixel, the exact covered length of each row in the pixel; a rectangle's coverage as
`rectCoverage` (the product of its shares); the clip rectangle's coverage multiplies it; the paint
at the pixel centre (`Ready.atF`), times coverage and alpha (the blend state does the rest). -/
def wgsl : String := "// Canvas 2D ops drawn into a canvas texture (Lean: L4Factoidal.PageCanvas.Gpu).
struct Size { w : f32, h : f32, p0 : f32, p1 : f32 };
@group(0) @binding(0) var<storage, read> ops : array<u32>;
@group(0) @binding(1) var<storage, read> edges : array<f32>;
@group(0) @binding(2) var<storage, read> tables : array<vec4<f32>>;
@group(0) @binding(3) var<uniform> size : Size;
@group(1) @binding(0) var img : texture_2d<f32>;
const OPW : u32 = 48u;
fn fw(o : u32, i : u32) -> f32 { return bitcast<f32>(ops[o * OPW + i]); }
fn uw(o : u32, i : u32) -> u32 { return ops[o * OPW + i]; }
struct VOut { @builtin(position) pos : vec4<f32>, @location(0) @interpolate(flat) op : u32 };
@vertex fn vs_canvas(@builtin(vertex_index) vi : u32, @builtin(instance_index) ii : u32) -> VOut {
  var cx = array<f32, 6>(fw(ii, 8u), fw(ii, 10u), fw(ii, 8u), fw(ii, 8u), fw(ii, 10u), fw(ii, 10u));
  var cy = array<f32, 6>(fw(ii, 9u), fw(ii, 9u), fw(ii, 11u), fw(ii, 11u), fw(ii, 9u), fw(ii, 11u));
  var out : VOut;
  out.pos = vec4<f32>(cx[vi] / size.w * 2.0 - 1.0, 1.0 - cy[vi] / size.h * 2.0, 0.0, 1.0);
  out.op = ii;
  return out;
}
fn share(a : f32, b : f32, p : f32) -> f32 { return max(0.0, min(p + 1.0, b) - max(p, a)); }
fn inside(w : i32, rule : u32) -> bool { if (rule == 0u) { return w != 0; } return (w & 1) != 0; }
fn edgeCov(o : u32, px : f32, py : f32) -> f32 {
  let first = uw(o, 3u);
  let count = uw(o, 4u);
  let rule = uw(o, 2u);
  var total = 0.0;
  for (var s = 0u; s < 16u; s = s + 1u) {
    let ys = py + (f32(s) + 0.5) / 16.0;
    var wind = 0;
    var xs : array<f32, 8>;
    var ds : array<i32, 8>;
    var n = 0u;
    for (var k = 0u; k < count; k = k + 1u) {
      let e = (first + k) * 5u;
      let ey0 = edges[e + 1u];
      let ey1 = edges[e + 3u];
      if (ey0 <= ys && ys < ey1) {
        let ex0 = edges[e];
        let x = ex0 + (ys - ey0) * (edges[e + 2u] - ex0) / (ey1 - ey0);
        let d = select(-1, 1, edges[e + 4u] > 0.0);
        if (x <= px) { wind = wind + d; }
        else if (x < px + 1.0 && n < 8u) { xs[n] = x; ds[n] = d; n = n + 1u; }
      }
    }
    for (var i = 1u; i < n; i = i + 1u) {
      var j = i;
      loop {
        if (j == 0u) { break; }
        if (xs[j - 1u] <= xs[j]) { break; }
        let tx = xs[j]; xs[j] = xs[j - 1u]; xs[j - 1u] = tx;
        let td = ds[j]; ds[j] = ds[j - 1u]; ds[j - 1u] = td;
        j = j - 1u;
      }
    }
    var len = 0.0;
    var start = px;
    var on = inside(wind, rule);
    for (var i = 0u; i < n; i = i + 1u) {
      let w2 = wind + ds[i];
      let on2 = inside(w2, rule);
      if (on && !on2) { len = len + xs[i] - start; }
      else if (!on && on2) { start = xs[i]; }
      wind = w2;
      on = on2;
    }
    if (on) { len = len + px + 1.0 - start; }
    total = total + len;
  }
  return min(1.0, total / 16.0);
}
fn table(o : u32, t0 : f32) -> vec4<f32> {
  var t = t0;
  if (t != t) { t = 0.0; }
  t = clamp(t, 0.0, 1.0);
  return tables[uw(o, 34u) + u32(floor(t * 1023.0 + 0.5))];
}
fn texel(o : u32, ix : i32, iy : i32) -> vec4<f32> {
  let cw = i32(uw(o, 37u));
  let ch = i32(uw(o, 38u));
  let flags = uw(o, 7u);
  var x = ix;
  var y = iy;
  if ((flags & 2u) != 0u) {
    x = clamp(x, 0, cw - 1);
    y = clamp(y, 0, ch - 1);
  } else {
    if (x < 0 || x >= cw) { if ((flags & 4u) != 0u) { x = ((x % cw) + cw) % cw; } else { return vec4<f32>(0.0); } }
    if (y < 0 || y >= ch) { if ((flags & 8u) != 0u) { y = ((y % ch) + ch) % ch; } else { return vec4<f32>(0.0); } }
  }
  return textureLoad(img, vec2<i32>(x + i32(uw(o, 35u)), y + i32(uw(o, 36u))), 0);
}
fn sampleImage(o : u32, u : f32, v : f32) -> vec4<f32> {
  if (abs(u) > 1.0e30 || abs(v) > 1.0e30 || u != u || v != v) { return vec4<f32>(0.0); }
  if ((uw(o, 7u) & 1u) == 0u) { return texel(o, i32(floor(u)), i32(floor(v))); }
  let fx = u - 0.5;
  let fy = v - 0.5;
  let x0 = i32(floor(fx));
  let y0 = i32(floor(fy));
  let tx = fx - floor(fx);
  let ty = fy - floor(fy);
  let top = mix(texel(o, x0, y0), texel(o, x0 + 1, y0), tx);
  let bot = mix(texel(o, x0, y0 + 1), texel(o, x0 + 1, y0 + 1), tx);
  return mix(top, bot, ty);
}
fn paint(o : u32, x : f32, y : f32) -> vec4<f32> {
  let kind = uw(o, 5u);
  if (kind == 0u) { return vec4<f32>(fw(o, 17u), fw(o, 18u), fw(o, 19u), fw(o, 20u)); }
  let u = fw(o, 21u) * x + fw(o, 23u) * y + fw(o, 25u);
  let v = fw(o, 22u) * x + fw(o, 24u) * y + fw(o, 26u);
  if (kind == 1u) {
    return table(o, ((u - fw(o, 27u)) * fw(o, 29u) + (v - fw(o, 28u)) * fw(o, 30u)) / fw(o, 31u));
  }
  if (kind == 2u) {
    let x0 = fw(o, 27u); let y0 = fw(o, 28u); let r0 = fw(o, 29u);
    let cdx = fw(o, 30u); let cdy = fw(o, 31u); let dr = fw(o, 32u); let a = fw(o, 33u);
    let pdx = u - x0;
    let pdy = v - y0;
    let b = pdx * cdx + pdy * cdy + r0 * dr;
    let c = pdx * pdx + pdy * pdy - r0 * r0;
    if (abs(a) < 1.0e-12) {
      if (b == 0.0) { return vec4<f32>(0.0); }
      let t = c / (2.0 * b);
      if (r0 + t * dr >= 0.0) { return table(o, t); }
      return vec4<f32>(0.0);
    }
    let disc = b * b - a * c;
    if (disc < 0.0) { return vec4<f32>(0.0); }
    let sq = sqrt(disc);
    let t1 = (b + sq) / a;
    let t2 = (b - sq) / a;
    let hi = max(t1, t2);
    let lo = min(t1, t2);
    if (r0 + hi * dr >= 0.0) { return table(o, hi); }
    if (r0 + lo * dr >= 0.0) { return table(o, lo); }
    return vec4<f32>(0.0);
  }
  return sampleImage(o, u, v);
}
@fragment fn fs_canvas(input : VOut) -> @location(0) vec4<f32> {
  let o = input.op;
  let px = floor(input.pos.x);
  let py = floor(input.pos.y);
  var cov = 0.0;
  if (uw(o, 0u) == 1u) {
    cov = min(1.0, share(fw(o, 40u), fw(o, 42u), px) * share(fw(o, 41u), fw(o, 43u), py));
  } else {
    cov = edgeCov(o, px, py);
  }
  let clip = min(1.0, share(fw(o, 12u), fw(o, 14u), px) * share(fw(o, 13u), fw(o, 15u), py));
  let k = cov * clip * fw(o, 16u);
  return paint(o, px + 0.5, py + 0.5) * k;
}
"

/-- The version of `wgsl` (the host keeps its pipelines while the version is the same). -/
def shaderVersion : Nat := 1

end L4Factoidal.PageCanvas.Gpu
