import Init

/- Closed rendering policy for the experimental lab, not a general GPU API.
   The host supplies actual device limits and preferred surface format. It must
   interpret the returned descriptors/trace, check numeric wire values and the
   actual Float32Array length, and stop on GPU errors. No theorem here verifies
   that interpreter, native handles, host facts, WGSL semantics, or the driver.
   Persistent allocation, resize/visibility/dirty decisions, and failure-path
   resource cleanup remain host policy in this first increment. -/
namespace NativeRenderPlan

inductive Mode where | window | offscreen | svgOffscreen | svgWindow | svgLayer | compositeWindow
  deriving Repr, BEq, DecidableEq
inductive Format where | rgba8unorm | bgra8unorm
  deriving Repr, BEq, DecidableEq
inductive Command where
  | beginPass | setPipeline | setBindGroup | draw | endPass
  | copyTextureToBuffer | submit | present | mapRead | readMapped | unmap
  deriving Repr, BEq, DecidableEq

def Mode.wire : Mode → String
  | .window => "window" | .offscreen => "offscreen"
  | .svgOffscreen => "svg-offscreen" | .svgWindow => "svg-window"
  | .svgLayer => "svg-layer" | .compositeWindow => "composite-window"

def Mode.surface : Mode → Bool
  | .window | .svgWindow | .compositeWindow => true
  | .offscreen | .svgOffscreen | .svgLayer => false

def Mode.storage : Mode → Bool
  | .svgOffscreen | .svgWindow | .svgLayer => true
  | .offscreen | .window | .compositeWindow => false

/-- A layer raster of the GPU compositor (record `2026-12-03-gpu-compositor-layers.md`, 9.9):
drawn into a texture that a later pass of the same frame reads; no readback, no submit. -/
def Mode.layer : Mode → Bool
  | .svgLayer => true
  | _ => false

/-- Bytes of one uniform slot of the composite pass: each op has two (its record and its sizes). -/
def compositeSlotBytes : Nat := 256
/-- Floats of the uniform buffer of the composite pass for each op: two slots. -/
def compositeFloatsPerOp : Nat := 2 * compositeSlotBytes / 4
def Format.wire : Format → String
  | .rgba8unorm => "rgba8unorm" | .bgra8unorm => "bgra8unorm"
def Command.wire : Command → String
  | .beginPass => "beginPass" | .setPipeline => "setPipeline"
  | .setBindGroup => "setBindGroup" | .draw => "draw" | .endPass => "endPass"
  | .copyTextureToBuffer => "copyTextureToBuffer" | .submit => "submit"
  | .present => "present" | .mapRead => "mapRead" | .readMapped => "readMapped"
  | .unmap => "unmap"

def commands (mode : Mode) : List Command :=
  [.beginPass,.setPipeline,.setBindGroup,.draw,.endPass] ++
  match mode with
  | .window | .svgWindow | .compositeWindow => [.submit,.present]
  | .offscreen | .svgOffscreen => [.copyTextureToBuffer,.submit,.mapRead,.readMapped,.unmap]
  | .svgLayer => []

structure DrawCall where
  vertexCount : Nat
  instanceCount : Nat
  firstVertex : Nat
  firstInstance : Nat
  deriving Repr, BEq

def drawCall : DrawCall := ⟨3,1,0,0⟩

inductive EntryPoint where | vertex | fragment
  deriving Repr, BEq, DecidableEq
inductive Layout where | automatic
  deriving Repr, BEq, DecidableEq
inductive Topology where | triangleList
  deriving Repr, BEq, DecidableEq
inductive BufferUse where | uniform | storage | copyDst | mapRead
  deriving Repr, BEq, DecidableEq
inductive TextureUse where | renderAttachment | copySrc | textureBinding
  deriving Repr, BEq, DecidableEq
inductive LoadOp where | clear
  deriving Repr, BEq, DecidableEq
inductive StoreOp where | store
  deriving Repr, BEq, DecidableEq

def EntryPoint.wire : EntryPoint → String
  | .vertex => "vertex" | .fragment => "fragment"
def Layout.wire : Layout → String | .automatic => "auto"
def Topology.wire : Topology → String | .triangleList => "triangle-list"
def BufferUse.wire : BufferUse → String
  | .uniform => "uniform" | .storage => "storage" | .copyDst => "copy-dst" | .mapRead => "map-read"
def TextureUse.wire : TextureUse → String
  | .renderAttachment => "render-attachment" | .copySrc => "copy-src" | .textureBinding => "texture-binding"
def LoadOp.wire : LoadOp → String | .clear => "clear"
def StoreOp.wire : StoreOp → String | .store => "store"

structure PipelineDescriptor where
  layout : Layout
  vertexEntry : EntryPoint
  fragmentEntry : EntryPoint
  topology : Topology
structure BindingDescriptor where
  index : Nat
  layoutIndex : Nat
  binding : Nat
structure PassDescriptor where
  clearR : Nat
  clearG : Nat
  clearB : Nat
  clearA : Nat
  load : LoadOp
  store : StoreOp

def pipeline : PipelineDescriptor := ⟨.automatic,.vertex,.fragment,.triangleList⟩
def bindGroup : BindingDescriptor := ⟨0,0,0⟩
def renderPass : PassDescriptor := ⟨0,0,0,1,.clear,.store⟩
def uniformUsage : List BufferUse := [.uniform,.copyDst]
def parameterUsage : Mode → List BufferUse
  | .svgOffscreen | .svgWindow | .svgLayer => [.storage,.copyDst] | _ => uniformUsage
def bindingType : Mode → String
  | .svgOffscreen | .svgWindow | .svgLayer => "read-only-storage" | _ => "uniform"
def readbackUsage : List BufferUse := [.copyDst,.mapRead]
def targetUsage : Mode → List TextureUse
  | .window | .svgWindow | .compositeWindow => [.renderAttachment]
  | .offscreen | .svgOffscreen => [.renderAttachment,.copySrc]
  | .svgLayer => [.renderAttachment,.textureBinding]

def rowBlocks (width : Nat) : Nat :=
  width / 64 + if width % 64 == 0 then 0 else 1
def bytesPerRow (width : Nat) : Nat := 256 * rowBlocks width
def readbackBytes (width height : Nat) : Nat := bytesPerRow width * height

-- Canonical RGBA8 copy rows cover every pixel and obey WebGPU's 256-byte
-- copyTextureToBuffer row alignment, including already aligned widths.
theorem bytesPerRow_aligned (width : Nat) : bytesPerRow width % 256 = 0 := by
  exact Nat.mul_mod_right _ _

theorem bytesPerRow_covers (width : Nat) : 4 * width ≤ bytesPerRow width := by
  by_cases h : width % 64 = 0
  · have whole : 64 * (width / 64) = width := by
      simpa [h] using Nat.div_add_mod width 64
    have exactRow : 4 * width = 256 * (width / 64) := by
      calc
        4 * width = 4 * (64 * (width / 64)) := congrArg (4 * ·) whole.symm
        _ = 256 * (width / 64) := (Nat.mul_assoc 4 64 (width / 64)).symm
    simp [bytesPerRow, rowBlocks, h, exactRow]
  · have remainder : width % 64 ≤ 64 := Nat.le_of_lt (Nat.mod_lt width (by decide))
    have bound : width ≤ 64 * (width / 64) + 64 := by
      calc
        width = 64 * (width / 64) + width % 64 := (Nat.div_add_mod width 64).symm
        _ ≤ 64 * (width / 64) + 64 := Nat.add_le_add_left remainder _
    have cover : 4 * width ≤ 256 * (width / 64 + 1) := by
      calc
        4 * width ≤ 4 * (64 * (width / 64) + 64) := Nat.mul_le_mul_left 4 bound
        _ = 256 * (width / 64 + 1) := by simp [Nat.mul_add, ← Nat.mul_assoc]
    simpa [bytesPerRow, rowBlocks, h] using cover

theorem readbackBytes_covers (width height : Nat) :
    (4 * width) * height ≤ readbackBytes width height := by
  exact Nat.mul_le_mul_right height (bytesPerRow_covers width)

/-- Most storage floats of an SVG scene: `NativeSVG.maxDataFloats`, 16 MiB of binary32
(the scene producer is not imported here). -/
def maxSceneFloats : Nat := 4194304

/-- The bytes that one binding of the parameters may hold: the storage limit for a scene, the
uniform limit for a uniform, and the whole buffer for the composite pass (it binds 64 bytes at a
time, with a dynamic offset). -/
def bindingCapacity (mode : Mode) (maxUniformBytes maxStorageBytes maxBufferBytes : Nat) : Nat :=
  if mode == .compositeWindow then maxBufferBytes
  else if mode.storage then maxStorageBytes else maxUniformBytes

-- Input-indexed plans retain the connection between each accepted request and
-- the values that were actually validated. Proof fields erase at extraction.
structure Plan (width height floatCount maxUniformBytes maxDimension maxStorageBytes maxBufferBytes : Nat) where
  mode : Mode
  format : Format
  widthPositive : 0 < width
  heightPositive : 0 < height
  widthBound : width ≤ maxDimension
  heightBound : height ≤ maxDimension
  floatsPositive : 0 < floatCount
  vec4Aligned : 4 * (floatCount / 4) = floatCount
  bindingBound : 4 * floatCount ≤ bindingCapacity mode maxUniformBytes maxStorageBytes maxBufferBytes
  bufferBound : 4 * floatCount ≤ maxBufferBytes
  copyBound : mode.surface = true ∨ readbackBytes width height ≤ maxBufferBytes
  svgBudget : mode.storage = true → floatCount ≤ maxSceneFloats
  offscreenFormat : mode.surface = true ∨ format = .rgba8unorm

def plan (mode format : String)
    (width height floatCount maxUniformBytes maxDimension : Nat)
    (maxStorageBytes : Nat := 0) (maxBufferBytes : Nat := 268435456) :
    Except String (Plan width height floatCount maxUniformBytes maxDimension maxStorageBytes maxBufferBytes) := do
  let selectedMode ← match mode with
    | "window" => pure Mode.window | "offscreen" => pure Mode.offscreen
    | "svg-offscreen" => pure Mode.svgOffscreen | "svg-window" => pure Mode.svgWindow
    | "svg-layer" => pure Mode.svgLayer | "composite-window" => pure Mode.compositeWindow
    | _ => throw "mode must be window, offscreen, svg-offscreen, svg-window, svg-layer or composite-window"
  let selectedFormat ← match format with
    | "rgba8unorm" => pure Format.rgba8unorm | "bgra8unorm" => pure Format.bgra8unorm
    | _ => throw "format must be rgba8unorm or bgra8unorm"
  -- the composite pass binds 64 bytes of its buffer at a time (contract 9.9)
  let capacity := bindingCapacity selectedMode maxUniformBytes maxStorageBytes maxBufferBytes
  if selectedMode == .compositeWindow && (floatCount % compositeFloatsPerOp != 0 || maxUniformBytes < 64) then
    throw "composite floatCount must be whole op slots, and a 64-byte uniform binding must fit"
  if copyBound : selectedMode.surface = true ∨ readbackBytes width height ≤ maxBufferBytes then
    if budget : selectedMode.storage = true → floatCount ≤ maxSceneFloats then
      if hw : 0 < width then
        if hh : 0 < height then
          if hwb : width ≤ maxDimension then
            if hhb : height ≤ maxDimension then
              if hp : 0 < floatCount then
                if ha : 4 * (floatCount / 4) = floatCount then
                  if hb : 4 * floatCount ≤ capacity then
                    if hbuffer : 4 * floatCount ≤ maxBufferBytes then
                      let actualFormat := if selectedMode.surface then selectedFormat else Format.rgba8unorm
                      return {
                        mode := selectedMode, format := actualFormat,
                        widthPositive := hw, heightPositive := hh,
                        widthBound := hwb, heightBound := hhb,
                        floatsPositive := hp, vec4Aligned := ha, bindingBound := hb,
                        bufferBound := hbuffer, copyBound, svgBudget := budget,
                        offscreenFormat := by cases selectedMode <;> simp_all [actualFormat, Mode.surface] }
                    else throw "parameter bytes exceed device buffer capacity"
                  else throw (if selectedMode.storage then "storage bytes exceed device limit" else "uniform bytes exceed device limit")
                else throw "floatCount must contain complete vec4 rows"
              else throw "floatCount must be positive"
            else throw "height exceeds device limit"
          else throw "width exceeds device limit"
        else throw "height must be positive"
      else throw "width must be positive"
    else throw s!"SVG parameter data exceeds {maxSceneFloats}-float budget"
  else throw "readback bytes exceed device buffer capacity"

theorem accepted_bounds {width height floatCount maxUniformBytes maxDimension maxStorageBytes maxBufferBytes : Nat}
    (p : Plan width height floatCount maxUniformBytes maxDimension maxStorageBytes maxBufferBytes) :
    0 < width ∧ 0 < height ∧ width ≤ maxDimension ∧ height ≤ maxDimension ∧
    0 < floatCount ∧ 4 * floatCount ≤ maxBufferBytes :=
  ⟨p.widthPositive,p.heightPositive,p.widthBound,p.heightBound,p.floatsPositive,p.bufferBound⟩

theorem accepted_uniform_rows {width height floatCount maxUniformBytes maxDimension maxStorageBytes maxBufferBytes : Nat}
    (p : Plan width height floatCount maxUniformBytes maxDimension maxStorageBytes maxBufferBytes) :
    4 * floatCount = 16 * (floatCount / 4) := by
  calc
    4 * floatCount = 4 * (4 * (floatCount / 4)) := congrArg (4 * ·) p.vec4Aligned.symm
    _ = 16 * (floatCount / 4) := (Nat.mul_assoc 4 4 (floatCount / 4)).symm

theorem draw_triangle : drawCall.vertexCount = 3 ∧ drawCall.instanceCount = 1 ∧
    drawCall.firstVertex = 0 ∧ drawCall.firstInstance = 0 := ⟨rfl,rfl,rfl,rfl⟩

theorem pipeline_contract : pipeline.layout = .automatic ∧ pipeline.vertexEntry = .vertex ∧
    pipeline.fragmentEntry = .fragment ∧ pipeline.topology = .triangleList := ⟨rfl,rfl,rfl,rfl⟩
theorem binding_contract : bindGroup.index = 0 ∧ bindGroup.layoutIndex = 0 ∧ bindGroup.binding = 0 :=
  ⟨rfl,rfl,rfl⟩
theorem pass_contract : renderPass.clearR = 0 ∧ renderPass.clearG = 0 ∧
    renderPass.clearB = 0 ∧ renderPass.clearA = 1 ∧ renderPass.load = .clear ∧ renderPass.store = .store :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem window_submit_before_present :
    commands .window = [.beginPass,.setPipeline,.setBindGroup,.draw,.endPass,.submit,.present] := rfl
/-- Kind: property. Says: a storage-backed window uses the same ordered surface commands
as a uniform-backed window. Does not say: the host, shader or driver executes them correctly. -/
theorem svg_window_commands : commands .svgWindow = commands .window := rfl

/-- Kind: property. Says: a storage-backed window allocates a storage binding and a surface
target. Does not say: the host supplies the correct device limits. -/
theorem svg_window_resources :
    parameterUsage .svgWindow = [.storage,.copyDst] ∧
    bindingType .svgWindow = "read-only-storage" ∧
    targetUsage .svgWindow = [.renderAttachment] := ⟨rfl,rfl,rfl⟩

theorem offscreen_copy_submit_map_read :
    commands .offscreen = [.beginPass,.setPipeline,.setBindGroup,.draw,.endPass,
      .copyTextureToBuffer,.submit,.mapRead,.readMapped,.unmap] := rfl
theorem offscreen_no_present : Command.present ∉ commands .offscreen := by
  simp [commands]

private def quote (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n") ++ "\""
private def number (n : Nat) : String := toString n
private def strings (xs : List String) : String := "[" ++ String.intercalate "," (xs.map quote) ++ "]"

/-- The clear colour of a pass: transparent for a layer raster, white for the composite (the
start of `samplePixel`), else today's. -/
def clearOf : Mode → List Nat
  | .svgLayer => [0,0,0,0]
  | .compositeWindow => [1,1,1,1]
  | _ => [renderPass.clearR,renderPass.clearG,renderPass.clearB,renderPass.clearA]

/-- One draw of the composite pass: two triangles of the op's quad. -/
def compositeDrawCall : DrawCall := ⟨6,1,0,0⟩

/-- The pipeline and bind group of the composite pass (contract 9.9). -/
def compositePipelineJSON : String :=
  "\"pipeline\":{\"layout\":\"explicit\",\"vertexEntry\":\"vs_composite\",\"fragmentEntry\":\"fs_composite\"," ++
  "\"topology\":\"triangle-list\",\"blend\":{\"color\":{\"src\":\"one\",\"dst\":\"one-minus-src-alpha\",\"operation\":\"add\"}," ++
  "\"alpha\":{\"src\":\"one\",\"dst\":\"one-minus-src-alpha\",\"operation\":\"add\"}}}," ++
  "\"bindGroup\":{\"index\":0,\"layoutIndex\":0,\"binding\":0,\"entries\":[" ++
  "{\"binding\":0,\"type\":\"texture\",\"sampleType\":\"float\",\"viewDimension\":\"2d\"}," ++
  "{\"binding\":1,\"type\":\"sampler\",\"filter\":\"linear\",\"address\":\"clamp-to-edge\"}," ++
  "{\"binding\":2,\"type\":\"uniform\",\"dynamicOffset\":true,\"size\":64}," ++
  "{\"binding\":3,\"type\":\"uniform\",\"dynamicOffset\":true,\"size\":16}]},"

def Plan.json {width height floatCount maxUniformBytes maxDimension maxStorageBytes maxBufferBytes : Nat}
    (p : Plan width height floatCount maxUniformBytes maxDimension maxStorageBytes maxBufferBytes) : String :=
  let composite := p.mode == .compositeWindow
  let target := match p.mode with
    | .window | .svgWindow => "\"surface\":{\"alphaMode\":\"opaque\",\"usage\":" ++
        strings ((targetUsage p.mode).map TextureUse.wire) ++ "}"
    | .compositeWindow => "\"surface\":{\"alphaMode\":\"opaque\",\"usage\":" ++
        strings ((targetUsage p.mode).map TextureUse.wire) ++ "}"
    | .svgLayer => "\"texture\":{\"usage\":" ++ strings ((targetUsage p.mode).map TextureUse.wire) ++ ",\"depth\":1}"
    | .offscreen | .svgOffscreen => "\"texture\":{\"usage\":" ++ strings ((targetUsage p.mode).map TextureUse.wire) ++ ",\"depth\":1}," ++
        "\"readback\":{\"offset\":0,\"bytesPerRow\":" ++ number (bytesPerRow width) ++
        ",\"rowsPerImage\":" ++ number height ++ ",\"bytes\":" ++ number (readbackBytes width height) ++
        ",\"usage\":" ++ strings (readbackUsage.map BufferUse.wire) ++ ",\"mapMode\":\"read\",\"copyExtent\":[" ++
        number width ++ "," ++ number height ++ ",1]}"
  "{\"abi\":\"lean-render-plan-v1\",\"mode\":" ++ quote p.mode.wire ++
  ",\"width\":" ++ number width ++ ",\"height\":" ++ number height ++
  ",\"format\":" ++ quote p.format.wire ++
  ",\"uniform\":{\"floatCount\":" ++ number floatCount ++ ",\"rowCount\":" ++ number (floatCount/4) ++
  ",\"bytes\":" ++ number (4*floatCount) ++ ",\"offset\":0,\"bindingType\":" ++ quote (bindingType p.mode) ++ ",\"usage\":" ++ strings ((parameterUsage p.mode).map BufferUse.wire) ++
  (if composite then ",\"slotBytes\":" ++ number compositeSlotBytes ++ ",\"dynamicOffset\":true" else "") ++ "}," ++
  (if composite then compositePipelineJSON else
  "\"pipeline\":{\"layout\":" ++ quote pipeline.layout.wire ++ ",\"vertexEntry\":" ++ quote pipeline.vertexEntry.wire ++
  ",\"fragmentEntry\":" ++ quote pipeline.fragmentEntry.wire ++ ",\"topology\":" ++ quote pipeline.topology.wire ++ "}," ++
  "\"bindGroup\":{\"index\":" ++ number bindGroup.index ++ ",\"layoutIndex\":" ++ number bindGroup.layoutIndex ++
  ",\"binding\":" ++ number bindGroup.binding ++ "},") ++
  "\"pass\":{\"clear\":[" ++ String.intercalate "," (clearOf p.mode |>.map number) ++
  "],\"load\":" ++ quote renderPass.load.wire ++ ",\"store\":" ++ quote renderPass.store.wire ++ "}," ++
  "\"draw\":{\"vertexCount\":" ++ number (if composite then compositeDrawCall.vertexCount else drawCall.vertexCount) ++
  ",\"instanceCount\":" ++ number drawCall.instanceCount ++
  ",\"firstVertex\":" ++ number drawCall.firstVertex ++
  ",\"firstInstance\":" ++ number drawCall.firstInstance ++ "}," ++ target ++
  (if composite then ",\"perOp\":[\"setScissor\",\"setBindGroup\",\"draw\"]" ++
      ",\"commands\":[\"beginPass\",\"setPipeline\",\"perOp\",\"endPass\",\"submit\",\"present\"]}"
   else ",\"commands\":[" ++ String.intercalate "," ((commands p.mode).map (quote ∘ Command.wire)) ++ "]}")

def request (mode format : String)
    (width height floatCount maxUniformBytes maxDimension : Nat)
    (maxStorageBytes : Nat := 0) (maxBufferBytes : Nat := 268435456) : String :=
  match plan mode format width height floatCount maxUniformBytes maxDimension maxStorageBytes maxBufferBytes with
  | .ok p => p.json
  | .error message => "{\"error\":" ++ quote message ++ "}"

@[export render_plan_request]
def requestABI (mode format : String)
    (width height floatCount maxUniformBytes maxDimension maxStorageBytes maxBufferBytes : UInt32) : String :=
  request mode format width.toNat height.toNat floatCount.toNat maxUniformBytes.toNat maxDimension.toNat maxStorageBytes.toNat maxBufferBytes.toNat

-- A surface with only enough buffer capacity for the scene still admits the plan.
#guard (plan "svg-window" "bgra8unorm" 480 240 16 32 4096 64 64).isOk
#guard (plan "svg-window" "bgra8unorm" 480 240 16 64 4096 32 64).isOk == false
#guard (plan "svg-window" "bgra8unorm" 480 240 (maxSceneFloats + 4) 32 4096 33554432
  33554432).isOk == false

-- The two modes of the GPU compositor (record 2026-12-03-gpu-compositor-layers.md, 9.9).
#guard (plan "svg-layer" "bgra8unorm" 100 50 16 64 4096 1024 1048576).isOk
#guard (request "svg-layer" "bgra8unorm" 100 50 16 64 4096 1024 1048576).startsWith
  "{\"abi\":\"lean-render-plan-v1\",\"mode\":\"svg-layer\",\"width\":100,\"height\":50,\"format\":\"rgba8unorm\""
#guard ((request "svg-layer" "bgra8unorm" 100 50 16 64 4096 1024 1048576).splitOn "\"clear\":[0,0,0,0]").length == 2
#guard ((request "svg-layer" "bgra8unorm" 100 50 16 64 4096 1024 1048576).splitOn "\"present\"").length == 1
#guard (plan "composite-window" "bgra8unorm" 1206 2334 256 65536 8192 0 1048576).isOk
#guard (plan "composite-window" "bgra8unorm" 1206 2334 100 65536 8192 0 1048576).isOk == false
#guard ((request "composite-window" "bgra8unorm" 1206 2334 256 65536 8192 0 1048576).splitOn "\"vertexCount\":6").length == 2
#guard ((request "composite-window" "bgra8unorm" 1206 2334 256 65536 8192 0 1048576).splitOn "\"clear\":[1,1,1,1]").length == 2

#print axioms svg_window_commands
#print axioms svg_window_resources

end NativeRenderPlan
