// The grouped shader's group stack is sized to the scene's nesting (SVG.lean, gpuDepthSteps and
// gpuDepthFor; finding 4.4 of docs/designissues/2026-12-03-bubblepopview-frame-path.md, issue
// https://github.com/danbri/factoidal-core/issues/1381). On the iPhone, the arrays of 64 made
// the ident page wait for the GPU; arrays sized to the scene did not.
//
// Checks, with the native library and a WebGPU adapter (lavapipe/llvmpipe on Linux):
//  1. A scene with group opacity nested 3 deep gets the shader of step 4.
//  2. The WGSL compiler (getCompilationInfo) accepts the grouped text of every step and the
//     plain text.
//  3. The scene drawn with the step-4 text and with the step-64 text gives equal pixels.
// Without an adapter or the library it prints NOT RUN and exits 0.
// Run: deno run --no-check --no-config --no-npm --node-modules-dir=none --unstable-webgpu --unstable-ffi --allow-read --allow-env --allow-ffi group_depth_gpu_test.ts
import {strict as assert} from "node:assert";
import {loadHTML} from "./native_html_engine.ts";

const library=Deno.env.get("WEB_RENDER_DYLIB")??["libweb-render.dylib","libweb-render.so"].map(n=>new URL(`./.build/web-render/engines/${n}`,import.meta.url).pathname)
  .find(p=>{try{Deno.statSync(p);return true;}catch{return false;}})??"";
const W=200,H=160;

const nested=(depth:number)=>{
  let inner=`<rect x="70" y="50" width="80" height="70" fill="#2050d0"/>`;
  for(let i=depth;i>0;i--)inner=`<g opacity="${(0.4+0.15*i).toFixed(2)}"><circle cx="${40+30*i}" cy="${30+25*i}" r="${22+4*i}" fill="${["#d02020","#20a040","#e0a000","#8020c0"][i%4]}"/>${inner}</g>`;
  return `<!doctype html><body style="margin:0;background:#fff"><svg width="${W}" height="${H}" viewBox="0 0 ${W} ${H}">${inner}</svg></body>`;
};
const stackText=(d:number)=>`array<vec4f,${d+1}>;var ids:array<u32,${d}>;var alphas:array<f32,${d}>;`;
const steps=[2,4,8,16,32,64];

let libraryPresent=false;try{Deno.statSync(library);libraryPresent=true;}catch{/* absent */}
const adapter=libraryPresent?await navigator.gpu?.requestAdapter():undefined;
if(!libraryPresent||!adapter){console.log(`NOT RUN group_depth_gpu_test: ${libraryPresent?"no WebGPU adapter":"no native library"}`);Deno.exit(0);}
const device=await adapter.requestDevice();
const engine=await loadHTML(library);

type Scene={width:number;height:number;data:number[]|Float32Array;wgsl:string;tiles:number[]|Uint32Array};
const scene=(html:string)=>engine.compile(html,W,H,{checks:false,url:"file:///group-depth.html"}) as unknown as Scene;

async function compiles(code:string) {
  const module=device.createShaderModule({code});
  const errors=(await module.getCompilationInfo()).messages.filter(m=>m.type==="error");
  return {module,errors:errors.map(m=>m.message)};
}

async function draw(s:Scene,code:string):Promise<Uint8Array> {
  const {module,errors}=await compiles(code);
  assert.deepEqual(errors,[],"WGSL errors");
  const format="rgba8unorm";
  const pipeline=device.createRenderPipeline({layout:"auto",vertex:{module,entryPoint:"vertex"},fragment:{module,entryPoint:"fragment",targets:[{format}]},primitive:{topology:"triangle-list"}});
  const data=s.data instanceof Float32Array?s.data:new Float32Array(s.data);
  const tiles=s.tiles instanceof Uint32Array?s.tiles:new Uint32Array(s.tiles);
  const params=device.createBuffer({size:Math.max(16,data.byteLength),usage:GPUBufferUsage.STORAGE|GPUBufferUsage.COPY_DST});
  const tileBuffer=device.createBuffer({size:Math.max(16,tiles.byteLength),usage:GPUBufferUsage.STORAGE|GPUBufferUsage.COPY_DST});
  device.queue.writeBuffer(params,0,data as Float32Array<ArrayBuffer>);
  device.queue.writeBuffer(tileBuffer,0,tiles as Uint32Array<ArrayBuffer>);
  const bind=device.createBindGroup({layout:pipeline.getBindGroupLayout(0),entries:[{binding:0,resource:{buffer:params}},{binding:1,resource:{buffer:tileBuffer}}]});
  const texture=device.createTexture({size:[s.width,s.height],format,usage:GPUTextureUsage.RENDER_ATTACHMENT|GPUTextureUsage.COPY_SRC});
  const row=Math.ceil(s.width*4/256)*256;
  const readback=device.createBuffer({size:row*s.height,usage:GPUBufferUsage.COPY_DST|GPUBufferUsage.MAP_READ});
  const encoder=device.createCommandEncoder();
  const pass=encoder.beginRenderPass({colorAttachments:[{view:texture.createView(),loadOp:"clear",storeOp:"store",clearValue:{r:0,g:0,b:0,a:0}}]});
  pass.setPipeline(pipeline);pass.setBindGroup(0,bind);pass.draw(3);pass.end();
  encoder.copyTextureToBuffer({texture},{buffer:readback,bytesPerRow:row},[s.width,s.height]);
  device.queue.submit([encoder.finish()]);
  await readback.mapAsync(GPUMapMode.READ);
  const mapped=new Uint8Array(readback.getMappedRange());
  const pixels=new Uint8Array(s.width*s.height*4);
  for(let y=0;y<s.height;y++)pixels.set(mapped.subarray(y*row,y*row+s.width*4),y*s.width*4);
  readback.unmap();
  for(const b of [params,tileBuffer,readback])b.destroy();texture.destroy();
  return pixels;
}

// 1. Nesting 3 gives step 4; nesting 1 gives step 2; no group gives the plain text.
const three=scene(nested(3));
assert.ok(three.wgsl.includes(stackText(4)),"nesting 3: step 4");
assert.ok(scene(nested(1)).wgsl.includes(stackText(2)),"nesting 1: step 2");
const plain=scene(`<!doctype html><body style="margin:0"><svg width="${W}" height="${H}"><rect x="10" y="10" width="50" height="40" fill="#2050d0"/></svg></body>`).wgsl;
assert.ok(!plain.includes("var ids:array<u32,"),"no group: plain text");

// 2. Every text compiles.
const texts=steps.map(d=>three.wgsl.replace(stackText(4),stackText(d)));
for(const [i,code] of [...texts,plain].entries()){
  const {errors}=await compiles(code);
  assert.deepEqual(errors,[],`WGSL ${i<steps.length?`step ${steps[i]}`:"plain"}`);
}

// 3. Step 4 and step 64 draw the same pixels; the scene is not blank.
const at4=await draw(three,texts[1]),at64=await draw(three,texts[5]);
let differ=0,painted=0;
for(let i=0;i<at4.length;i+=4){
  if(at4[i]!==at64[i]||at4[i+1]!==at64[i+1]||at4[i+2]!==at64[i+2]||at4[i+3]!==at64[i+3])differ++;
  if(at4[i+3]>0&&(at4[i]<250||at4[i+1]<250||at4[i+2]<250))painted++;
}
assert.equal(differ,0,"pixels of step 4 and step 64");
assert.ok(painted>1000,`painted pixels: ${painted}`);
console.log(`ok group_depth_gpu_test: adapter ${adapter.info?.description||adapter.info?.vendor||"?"}; ${steps.length} grouped texts and the plain text compile; nesting 3 at step 4 and step 64: ${W*H} pixels equal, ${painted} painted`);
device.destroy();
