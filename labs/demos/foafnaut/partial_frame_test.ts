// Partial compile of a layer (NativeSVG.compileRetained, WebPaint.retainedAnswer), counted by
// the engine: a frame in which one shape moved compiles that primitive and keeps the others,
// and the bytes are those of the plain compile; a frame with no change does no work. The
// number compiled does not depend on the size of the page. Native library only (the counts
// need the engine that has them); Wasm is covered by the same Lean code.
// Run: deno test --no-check --no-config --no-npm --node-modules-dir=none --unstable-ffi --allow-read --allow-ffi partial_frame_test.ts
import {strict as assert} from "node:assert";
import {loadHTML,type HTMLLayers} from "./native_html_engine.ts";
import {prepareHTML,loadFontFile} from "./native_html_document.ts";

const library=Deno.env.get("WEB_RENDER_DYLIB")??new URL("./.build/web-render/engines/libweb-render.dylib",import.meta.url).pathname;
const noLibrary=(()=>{try{Deno.statSync(library);return false;}catch{return true;}})();
const url=new URL("./pages/partial-frame.html",import.meta.url).href;

const page=(n:number)=>`<!doctype html><body style="margin:0">
<svg width="800" height="${Math.max(600,Math.ceil(n/20)*40+60)}" viewBox="0 0 800 ${Math.max(600,Math.ceil(n/20)*40+60)}">
<g id="mover"><rect x="10" y="10" width="20" height="20" fill="#336699"/></g>
<g id="group"><path d="M40 12 q 8 -8 16 0 t 16 0 v 10 h -32 z" fill="#884400"/><path d="M90 12 q 8 -8 16 0 t 16 0 v 10 h -32 z" fill="#448800"/><path d="M140 12 c 8 -8 16 8 24 0 v 10 h -24 z" fill="#004488"/></g>
${Array.from({length:n},(_,i)=>`<circle cx="${20+(i%20)*40}" cy="${60+Math.floor(i/20)*40}" r="14" fill="#cc6600"/>`).join("")}
</svg></body>`;
const shell={tabs:[{title:"t"}],active:0,address:url,focused:false,canBack:false,canForward:false,loading:false,scale:1,theme:"light",pages:1,scroll:0,pressed:""};

const sameBytes=(a:ArrayLike<number>,b:ArrayLike<number>,what:string)=>{
  assert.equal(a.length,b.length,`${what}: length`);
  for(let i=0;i<a.length;i++)if(!(a[i]===b[i]||(Number.isNaN(a[i])&&Number.isNaN(b[i]))))assert.fail(`${what}: differs at ${i}: ${a[i]} vs ${b[i]}`);
};

Deno.test({name:"partial compile counts and bytes",ignore:noLibrary,sanitizeResources:false,sanitizeOps:false,fn:async()=>{
  const engine=await loadHTML(library);
  await loadFontFile(engine,new URL("../../../third_party/fonts/noto-sans/NotoSans-Regular.ttf",import.meta.url).pathname,"Noto Sans");
  for(const n of [40,800]){
    const html=page(n);
    const doc=await prepareHTML(engine as never,url,undefined,html);
    const nodes=(engine.inspect(doc.source,{url}) as unknown as {nodes:{id:number;attributes:Record<string,string>}[]}).nodes;
    const mover=nodes.find(x=>x.attributes.id==="mover")!.id;
    const base=doc.request(800,600).options;
    const at=(x:number,extra:Record<string,unknown>={})=>({...base,shell,checks:false,commands:[{op:"setAttribute",nodeId:mover,name:"transform",value:`translate(${x} 0)`}],...extra});
    const damageOf=(l:HTMLLayers)=>(l.page as unknown as {damage?:{id:number;base:number|null;rects:number[][]|null}}).damage;
    engine.compileLayers(doc.source,800,600,at(0));
    engine.compileLayers(doc.source,800,600,at(5));
    engine.frameWork(true);
    const frame=engine.compileLayers(doc.source,800,600,at(90));
    const work=engine.frameWork(true)!;
    const d=damageOf(frame);
    assert(d,"the answer has a damage record");
    assert(d.base!==null&&d.rects,"damage against the last frame");
    assert.equal(work.layouts,0,"no layout");
    // One primitive moved: it is compiled again or keeps its geometry, and the others are kept.
    assert.equal(work.recompiled!+work.moved!,1,`changed at n=${n}: ${JSON.stringify(work)}`);
    assert(work.reused!>=n,`reused at n=${n}: ${JSON.stringify(work)}`);
    // The rectangles cover only the rows of the moved rect (its row of tiles, and a little).
    const damagedRows=new Set(d.rects.flatMap(([, y,,h])=>Array.from({length:h},(_,i)=>y+i)));
    assert(damagedRows.size<=4*32,`few damaged rows, got ${damagedRows.size}`);
    // The move of a group of curved paths: no curve is flattened again, all three keep their
    // geometry, and the bytes are those of the plain compile (below).
    const group=nodes.find(x=>x.attributes.id==="group")!.id;
    const both=(x:number,g:number,extra:Record<string,unknown>={})=>({...base,shell,checks:false,commands:[{op:"setAttribute",nodeId:mover,name:"transform",value:`translate(${x} 0)`},{op:"setAttribute",nodeId:group,name:"transform",value:`translate(${g} 3)`}],...extra});
    engine.compileLayers(doc.source,800,600,both(90,0));
    engine.compileLayers(doc.source,800,600,both(90,7));
    engine.frameWork(true);
    const shifted=engine.compileLayers(doc.source,800,600,both(90,31));
    const groupWork=engine.frameWork(true)!;
    assert.equal(groupWork.recompiled,0,`group move flattens nothing: ${JSON.stringify(groupWork)}`);
    assert.equal(groupWork.moved,3,`group move: ${JSON.stringify(groupWork)}`);
    const groupPlain=engine.compileLayers(doc.source,800,600,both(90,31,{retained:false}));
    sameBytes(shifted.page.data,groupPlain.page.data,`group move data n=${n}`);
    sameBytes(shifted.page.tiles as ArrayLike<number>,groupPlain.page.tiles as ArrayLike<number>,`group move tiles n=${n}`);
    // The same frame again: the kept answer, nothing to draw.
    // (The frames of the group move above took the kept slots, so `frame` is compiled once more.)
    const first=engine.compileLayers(doc.source,800,600,at(90));
    engine.frameWork(true);
    const again=engine.compileLayers(doc.source,800,600,at(90));
    assert.equal(damageOf(again)!.id,damageOf(first)!.id,"a frame with no change answers the same id");
    assert.equal(engine.frameWork(true)!.recompiled,0,"a frame with no change compiles nothing");
    // The bytes are those of the plain compile of the same frame.
    const plain=engine.compileLayers(doc.source,800,600,at(90,{retained:false}));
    assert(damageOf(plain)===undefined,"the plain path answers no damage");
    assert.equal(frame.page.primitiveCount,plain.page.primitiveCount);
    sameBytes(frame.page.data,plain.page.data,`data n=${n}`);
    sameBytes(frame.page.tiles as ArrayLike<number>,plain.page.tiles as ArrayLike<number>,`tiles n=${n}`);
  }
}});

// A text change that lays the page out again (issue 450): the layout makes every primitive a
// new object; those equal in value to the last frame's are kept (WebPaint.samePrimitive), so a
// changed digit compiles a few primitives, not the page, and the bytes are those of the plain
// compile.
Deno.test({name:"a relayout keeps the primitives it did not change",ignore:noLibrary,sanitizeResources:false,sanitizeOps:false,fn:async()=>{
  const engine=await loadHTML(library);
  await loadFontFile(engine,new URL("../../../third_party/fonts/noto-sans/NotoSans-Regular.ttf",import.meta.url).pathname,"Noto Sans");
  const rows=Array.from({length:200},(_,i)=>`<p style="margin:2px;border:1px solid #888">Row ${i} of a page that does not change</p>`).join("");
  const html=`<!doctype html><body style="margin:0"><p id="tick">0</p>${rows}</body>`;
  const doc=await prepareHTML(engine as never,url,undefined,html);
  const nodes=(engine.inspect(doc.source,{url}) as unknown as {nodes:{id:number;attributes:Record<string,string>}[]}).nodes;
  // inspect lists elements; the text node of #tick is the next node.
  const tick=nodes.find(x=>x.attributes.id==="tick")!.id+1;
  const base=doc.request(800,600).options;
  const at=(digit:number,extra:Record<string,unknown>={})=>({...base,shell,checks:false,
    commands:[{op:"replaceData",nodeId:tick,offset:0,count:1,value:String(digit)}],...extra});
  engine.compileLayers(doc.source,800,600,at(1));
  engine.compileLayers(doc.source,800,600,at(2));
  engine.frameWork(true);
  const frame=engine.compileLayers(doc.source,800,600,at(3));
  const work=engine.frameWork(true)!;
  const plain=engine.compileLayers(doc.source,800,600,at(3,{retained:false}));
  assert.equal(work.layouts,1,`the text change lays out: ${JSON.stringify(work)}`);
  assert(frame.page.primitiveCount>=60,`a page with many primitives: ${frame.page.primitiveCount}`);
  assert(work.recompiled!+work.moved!<=4,`a changed digit compiles a few primitives: ${JSON.stringify(work)}`);
  sameBytes(frame.page.data,plain.page.data,"relayout data");
  sameBytes(frame.page.tiles as ArrayLike<number>,plain.page.tiles as ArrayLike<number>,"relayout tiles");
}});

// Primitives that paint nothing (WebPaint.paintsNothing, finding 4.1 of
// docs/designissues/2026-12-03-bubblepopview-frame-path.md): a shape and a group whose opacity
// goes 0, 0.5, 0, and a shape that moves from off the canvas onto it and off again. The kept
// compile must not keep the empty record of a skipped frame for a visible one (LeafKey.movedOf),
// nor a visible record for a skipped one: each frame's bytes are those of the plain compile.
Deno.test({name:"skipped primitives through the kept compile",ignore:noLibrary,sanitizeResources:false,sanitizeOps:false,fn:async()=>{
  const engine=await loadHTML(library);
  await loadFontFile(engine,new URL("../../../third_party/fonts/noto-sans/NotoSans-Regular.ttf",import.meta.url).pathname,"Noto Sans");
  const ring=(cx:number,cy:number)=>`M${cx-60} ${cy} A60 30 0 1 0 ${cx+60} ${cy} A60 30 0 1 0 ${cx-60} ${cy} Z`;
  const html=`<!doctype html><body style="margin:0"><svg width="800" height="600" viewBox="0 0 800 600">
<rect x="0" y="0" width="800" height="600" fill="#eeeeee"/>
<path id="fade" d="${ring(200,150)}" fill="none" stroke="#c03030" stroke-width="3"/>
<g id="groupfade"><path d="${ring(500,150)}" fill="#3060c0" stroke="#203040" stroke-width="3"/><circle cx="500" cy="150" r="20" fill="#30c060"/></g>
<path id="enter" d="${ring(200,400)}" fill="#a0a030" stroke="#000000" stroke-width="3"/>
</svg></body>`;
  const doc=await prepareHTML(engine as never,url,undefined,html);
  const nodes=(engine.inspect(doc.source,{url}) as unknown as {nodes:{id:number;attributes:Record<string,string>}[]}).nodes;
  const id=(name:string)=>nodes.find(x=>x.attributes.id===name)!.id;
  const base=doc.request(800,600).options;
  const steps:[string,string,string][]=[["0","0","translate(-2000 0)"],["0.5","0.5","translate(-2000 0)"],["0","0","translate(0 0)"],
    ["0.5","0","translate(30 0)"],["0","0.5","translate(-2000 0)"],["0","0","translate(0 0)"],["0.5","0.5","translate(5 0)"]];
  const at=([o,g,t]:[string,string,string],extra:Record<string,unknown>={})=>({...base,shell,checks:false,commands:[
    {op:"setAttribute",nodeId:id("fade"),name:"opacity",value:o},
    {op:"setAttribute",nodeId:id("groupfade"),name:"opacity",value:g},
    {op:"setAttribute",nodeId:id("enter"),name:"transform",value:t}],...extra});
  engine.frameWork(true);
  const kept=steps.map(s=>engine.compileLayers(doc.source,800,600,at(s)));
  const work=engine.frameWork(true)!;
  steps.forEach((s,i)=>{
    const plain=engine.compileLayers(doc.source,800,600,at(s,{retained:false}));
    assert.equal(kept[i].page.primitiveCount,plain.page.primitiveCount,`step ${i} primitives`);
    sameBytes(kept[i].page.data,plain.page.data,`step ${i} ${JSON.stringify(s)} data`);
    sameBytes(kept[i].page.tiles as ArrayLike<number>,plain.page.tiles as ArrayLike<number>,`step ${i} ${JSON.stringify(s)} tiles`);
  });
  // The frames were kept compiles (not one layout each), and a skipped frame is smaller.
  assert(work.reused!>0,`the kept compile served: ${JSON.stringify(work)}`);
  assert(kept[0].page.data.length<kept[1].page.data.length,`skipped records are small: ${kept[0].page.data.length} vs ${kept[1].page.data.length}`);
}});
