import SVGRaster

/-! # Differential checks of the CPU raster, run as native code

These checks were `#guard` lines at the end of `SVGRaster.lean`. A `#guard` runs in the Lean
interpreter when its module compiles, and these ones draw whole scenes several times: on
2026-12-03 they took 843 s of the 847 s compile of `SVGRaster` (Lean profiler, section 6 C2 of
`docs/designissues/2026-12-03-lean-build-caching.md`; https://github.com/danbri/factoidal-core/issues/1390).
Each check here has the same expression and the same expected value as its `#guard` had.
`build-web-render.sh --native` compiles this file to C, links it with the engine's objects and
runs it; the build fails when a check fails. With `--wasm` or `--source-only` there is no native
link, so the script runs it in the interpreter (`lean --run`), as before.

Rule (skill `foafnaut`, build section): a check that takes more than about 1 s as a `#guard`
goes here, not in the module. -/

-- Each check is a function of `Unit`, run when `main` calls it. Without this option the compiler
-- may move a closed expression to a constant that is computed when the program starts, so the
-- time printed for each check would be 0.
set_option compiler.extract_closed false

namespace NativeSVG.Raster.Checks

/-- Opaque blue covers red inside the group. Only their already-composed pixel is blended with
white. Fading the children separately would leave red behind. -/
def overlapGroupOpacity : Bool :=
  match parse "<svg xmlns='http://www.w3.org/2000/svg' width='4' height='4'><g opacity='0.5'><rect width='4' height='4' fill='red'/><rect width='4' height='4' fill='blue'/></g></svg>" 4 4 with
  | .error _ => false
  | .ok s =>
    let pixels := s.rgba
    let i := 4 * (1 * 4 + 1)
    pixels[i]! == 128 && pixels[i+1]! == 128 && pixels[i+2]! == 255 && pixels[i+3]! == 255

/-- A small scene with each kind of record the fast form treats apart: a rectangle fill
(prepared as a plain rectangle test), a stroked circle with opacity, an even-odd path, a
linear gradient and a transform. -/
def guardScene (_ : Unit) : Option Scene := (parse ("<svg xmlns='http://www.w3.org/2000/svg' width='40' height='36'>" ++
  "<defs><linearGradient id='g'><stop offset='0' stop-color='yellow'/><stop offset='1' stop-color='purple'/></linearGradient></defs>" ++
  "<rect x='1.5' y='2.25' width='30' height='7' fill='url(#g)'/><rect x='3' y='12' width='9.5' height='4.5' fill='red'/>" ++
  "<circle cx='25' cy='22' r='9' fill='blue' stroke='green' stroke-width='2' opacity='0.5'/>" ++
  "<path d='M2 34 L18 19 L22 35 Z M8 30 L16 24 L17 32 Z' fill='#808000' fill-rule='evenodd'/>" ++
  "<g transform='rotate(20 20 18)'><rect x='14' y='6' width='12' height='5' fill='teal' stroke='black'/>" ++
  "<path d='M30 4 L38 12 L31 14 Z' fill='navy'/></g>" ++
  "<g transform='translate(0.3 0.7)'><path d='M24 26 C 30 20, 36 30, 38 34 L 26 35 Z' fill='maroon'/></g>" ++
  "<svg x='2' y='18' width='12' height='12' overflow='hidden'><circle cx='6' cy='6' r='9' fill='orange' stroke='black' stroke-dasharray='2 1'/>" ++
  "<path d='M0 0 L12 6 L0 12 Z' fill='gray' fill-opacity='0.7'/></svg>" ++
  "<ellipse cx='30' cy='8' rx='7' ry='4' fill='none' stroke='crimson' stroke-width='1.5' stroke-dasharray='3 2'/>" ++
  "<path d='M4 4 Q 12 0 18 8' fill='none' stroke='black' stroke-width='1' stroke-linejoin='miter'/></svg>") 40 36).toOption

/-- A primitive wholly off the grid, on any side, is listed in no tile (the tile index clamps to
the edge, so it was listed in the tiles of the edge); one of opacity 0 in none. -/
def offGridScene (_ : Unit) : Option Scene := (parse ("<svg xmlns='http://www.w3.org/2000/svg' width='40' height='36'>" ++
  "<circle cx='-100' cy='10' r='5' fill='red'/><circle cx='200' cy='10' r='5' fill='red' stroke='black'/>" ++
  "<rect x='5' y='-90' width='4' height='4' fill='blue'/><rect x='5' y='300' width='4' height='4' fill='blue'/>" ++
  "<rect x='2' y='2' width='20' height='20' fill='green' opacity='0'/>" ++
  "<rect x='2' y='2' width='4' height='4' fill='teal'/></svg>") 40 36).toOption

/-- A path zoomed by `k`, far past its tiles when `k` is large. -/
def zoomScene (k : String) : Option Scene := (parse ("<svg xmlns='http://www.w3.org/2000/svg' width='32' height='28' viewBox='0 0 96 80'>" ++
  "<g transform='translate(48 40) scale(" ++ k ++ ") translate(-48 -40)'>" ++
  "<path d='M10 70 Q48 -20 86 70 C70 90 26 90 10 70Z M40 40 C42 36 54 36 56 40 C58 46 50 50 48 50 C46 50 38 46 40 40Z' fill='#204080' fill-rule='evenodd'/>" ++
  "<path d='M47 37 L49 37 L49.5 39 L46.5 39Z' fill='#d04020' transform='rotate(30 48 38)'/></g></svg>") 32 28).toOption

/-- A nested svg with a path zoomed far past its clip. -/
def clippedZoom (_ : Unit) : Option Scene := (parse ("<svg xmlns='http://www.w3.org/2000/svg' width='48' height='26'>" ++
  "<svg x='4' y='4' width='22' height='22' viewBox='0 0 96 96' overflow='hidden'><g transform='translate(48 48) scale(40) translate(-48 -48)'>" ++
  "<path d='M10 70 Q48 -20 86 70 C70 90 26 90 10 70Z' fill='#204080'/><circle cx='48' cy='48' r='0.4' fill='#d04020'/>" ++
  "<path d='M44 44 Q48 40 52 44 T60 44 L56 52 Z' fill='none' stroke='#802020' stroke-width='0.3' stroke-linejoin='round'/></g></svg>" ++
  "<rect x='36' y='4' width='10' height='18' fill='teal'/></svg>") 48 26).toOption

/-- A stroke across several tiles, with round joins and miter joins. -/
def strokeScene (_ : Unit) : Option Scene := (parse ("<svg xmlns='http://www.w3.org/2000/svg' width='64' height='24'>" ++
  "<path d='M4 20 L12 4 L20 22 L28 5 L36 20 L44 4 L58 22' fill='none' stroke='#802020' stroke-width='3' stroke-linejoin='round'/>" ++
  "<path d='M6 14 Q32 -6 58 14' fill='none' stroke='navy' stroke-width='2' stroke-linejoin='miter'/></svg>") 64 24).toOption

/-- The tile words of the first form, with a list of pairs for each tile (`tilesOfListingsRef`). -/
def refTiles (s : Scene) : Array Nat :=
  tilesOfListingsRef s.width s.height s.compiled
    (s.compiled.toArray.map (Primitive.tileListing s.mapping ((s.width+tileSize-1)/tileSize) ((s.height+tileSize-1)/tileSize)))

/-- The checks, in the order of the former `#guard` lines. Each value is the `#guard`'s
expression, unchanged. -/
def checks : List (String × (Unit → Bool)) := [
  -- Group opacity composes the group first.
  ("overlap-group-opacity", fun _ => overlapGroupOpacity),
  -- The fast form gives the reference bytes on the guard scene, for the whole target and a band
  -- of rows; the tile edge lists (`rasterTiles`) give the same reference bytes.
  ("guard-scene: rasterFast and rasterTiles = rasterSpec", fun _ =>
    ((guardScene ()).map fun s => let r := (s.rasterSpec 0 s.height).data;
      (s.rasterFast 0 s.height).data == r && (s.rasterTiles 0 s.height).data == r) == some true),
  ("guard-scene: rasterFast rows 9 to 28 = rasterSpec", fun _ =>
    ((guardScene ()).map fun s => (s.rasterFast 9 20).data == (s.rasterSpec 9 20).data) == some true),
  ("guard-scene: rgba size", fun _ =>
    ((guardScene ()).map fun s => (s.rgba.size,s.width*s.height*4)) == some (40*36*4,40*36*4)),
  -- Off-grid and opacity 0 primitives are listed in no tile; the tiled raster is the raster of
  -- every record at every pixel.
  ("off-grid: tile listing sizes", fun _ =>
    ((offGridScene ()).map fun s => s.compiled.map fun p => (p.tileListing s.mapping 2 2).tiles.size) == some [0,0,0,0,0,1]),
  ("off-grid: rasterSpec = rasterAll", fun _ =>
    ((offGridScene ()).map fun s => (s.rasterSpec 0 s.height).data == (s.rasterAll 0 s.height).data) == some true),
  -- The tile edge lists give the reference bytes on a path zoomed far past its tiles.
  ("zoom 1: rasterTiles = rasterSpec", fun _ =>
    ((zoomScene "1").map fun s => (s.rasterTiles 0 s.height).data == (s.rasterSpec 0 s.height).data) == some true),
  ("zoom 40: rasterTiles = rasterSpec", fun _ =>
    ((zoomScene "40").map fun s => (s.rasterTiles 0 s.height).data == (s.rasterSpec 0 s.height).data) == some true),
  -- The tile lists (paint boxes cut to the clips) give the bytes of every record at every pixel.
  ("guard-scene: rasterSpec = rasterAll", fun _ =>
    ((guardScene ()).map fun s => (s.rasterSpec 0 s.height).data == (s.rasterAll 0 s.height).data) == some true),
  ("clipped zoom: rasterSpec and rasterTiles = rasterAll", fun _ =>
    ((clippedZoom ()).map fun s => let r := (s.rasterAll 0 s.height).data;
      (s.rasterSpec 0 s.height).data == r && (s.rasterTiles 0 s.height).data == r) == some true),
  -- The zoomed path (record row 2), whose own box covers every tile, is listed only in the one
  -- tile that its clip meets.
  ("clipped zoom: path listed in one tile", fun _ =>
    ((clippedZoom ()).map fun s => let g : Grid := ⟨s.tiles⟩;
      ((List.range (g.across*g.down)).filter fun t => (g.rows t).contains 2).length) == some 1),
  -- A stroke across several tiles: the tiles' piece lists give the reference bytes, and the
  -- tiles list different pieces.
  ("stroke: rasterTiles = rasterAll", fun _ =>
    ((strokeScene ()).map fun s => (s.rasterTiles 0 s.height).data == (s.rasterAll 0 s.height).data) == some true),
  ("stroke: tiles list different pieces", fun _ =>
    ((strokeScene ()).map fun s =>
      let g : Grid := ⟨s.tiles⟩
      let sizes := (List.range (g.across*g.down)).filterMap fun t =>
        if (g.rows t).isEmpty then none
        else some ((List.range (cellsPerSide*cellsPerSide)).foldl (fun n c => n+((g.pieceList (g.edgeWord t 0) c).map (·.size)).getD 0) 0)
      decide (sizes.eraseDups.length > 1)) == some true),
  -- Edge lists are made: the zoomed scene's tile words hold lists shorter than the paths.
  ("zoom 40: edge lists shorter than the paths", fun _ =>
    ((zoomScene "40").map fun s =>
      let g : Grid := ⟨s.tiles⟩
      (List.range (g.across*g.down)).any fun t => (List.range (g.rows t).length).any fun k =>
        (List.range cellsPerSide).any fun b => match g.edgeList (g.edgeWord t k) b with | some e => e.size < 8 | none => false) == some true),
  -- The tile words written by counting (`tilesOfListingsRows`) are those of the first form, on
  -- every scene above.
  ("all scenes: tile words = refTiles", fun _ =>
    [guardScene (),zoomScene "1",zoomScene "40",clippedZoom (),strokeScene ()].all fun o =>
      (o.map fun s => refTiles s == s.tiles) == some true),
  -- Cells list fewer pieces than their tile: on the stroke scene some tile's cells list
  -- different numbers of pieces.
  ("stroke: cells list different numbers of pieces", fun _ =>
    ((strokeScene ()).map fun s =>
      let g : Grid := ⟨s.tiles⟩
      (List.range (g.across*g.down)).any fun t => !(g.rows t).isEmpty &&
        ((List.range (cellsPerSide*cellsPerSide)).map fun c => ((g.pieceList (g.edgeWord t 0) c).map (·.size)).getD 0).eraseDups.length > 1) == some true)
]

end NativeSVG.Raster.Checks

open NativeSVG.Raster.Checks in
/-- Runs each check, prints one line for each and `N pass, M fail (out of T)`; exit 1 when a
check fails. -/
def main : IO UInt32 := do
  let mut pass := 0
  let mut fail := 0
  for (name, check) in checks do
    let start ← IO.monoMsNow
    let ok ← IO.lazyPure check
    let ms := (← IO.monoMsNow) - start
    if ok then
      pass := pass + 1
      IO.println s!"PASS {name} ({ms} ms)"
    else
      fail := fail + 1
      IO.println s!"FAIL {name} ({ms} ms)"
  IO.println s!"SVGRasterChecks: {pass} pass, {fail} fail (out of {checks.length})"
  return (if fail == 0 then 0 else 1)
