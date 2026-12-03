// A scroll inside the laid-out band and primitives that paint nothing (WebPaint.paintsNothing,
// finding 4.1 of docs/designissues/2026-12-03-bubblepopview-frame-path.md, issue
// https://github.com/danbri/factoidal-core/issues/1381 item 1).
//
// The page layer is a band of rows taller than the view (WebDocument.pageLayer, Band); a scroll
// inside its keep range is drawn by the host from the band it has, moved by the scroll offset,
// with no engine call. The cull box of the band is the band itself (`cull`, `cullNodes`), so a
// primitive skipped as off the canvas is off the band, and no row that a scroll inside the keep
// range can show holds it. Test: the band made at scroll S1, read at the rows of scroll S2 (in its
// keep range), against the band that a fresh call makes at S2. CPU pixels of the native library.
// Run: deno test --no-check --no-config --no-npm --node-modules-dir=none --unstable-ffi --allow-read --allow-ffi --allow-env cull_scroll_test.ts
import {strict as assert} from "node:assert";
import {loadHTML,nativeBackends,unpackAnswer} from "./native_html_engine.ts";

const library=Deno.env.get("WEB_RENDER_DYLIB")??["libweb-render.dylib","libweb-render.so"].map(n=>new URL(`./.build/web-render/engines/${n}`,import.meta.url).pathname)
  .find(p=>{try{Deno.statSync(p);return true;}catch{return false;}})??"";
const noLibrary=(()=>{try{Deno.statSync(library);return false;}catch{return true;}})();
const W=640,H=600;

// Rings (paths of arcs) every 140 rows down a page of 3,200 rows, stroked, some filled, some of
// opacity 0, in a group of opacity 0 or 0.5, and wide strokes that reach past their path.
const ring=(cx:number,cy:number,rx:number,ry:number)=>`M${cx-rx} ${cy} A${rx} ${ry} 0 1 0 ${cx+rx} ${cy} A${rx} ${ry} 0 1 0 ${cx-rx} ${cy} Z`;
const shapes=Array.from({length:22},(_,i)=>{
  const y=60+i*140,x=80+(i*97)%460;
  const fill=i%3===0?"#3060c0":"none",opacity=i%5===4?' opacity="0"':"";
  const shape=`<path d="${ring(x,y,70,40)}" fill="${fill}" stroke="#c03030" stroke-width="${i%4===1?40:3}"${opacity}/>`;
  return i%7===3?`<g opacity="${i%2?0:0.5}">${shape}<circle cx="${x}" cy="${y}" r="12" fill="#30c060"/></g>`:shape;
}).join("");
const page=`<!doctype html><body style="margin:0"><svg width="${W}" height="3200" viewBox="0 0 ${W} 3200">${shapes}</svg></body>`;
const shell=(scroll:number)=>({tabs:[{title:"t"}],active:0,address:"file:///cull.html",focused:false,canBack:false,canForward:false,loading:false,scale:1,theme:"light",pages:1,scroll,pressed:""});

type Band={top:number;view:number;bandTop:number;bandHeight:number;keepFrom:number;keepTo:number};
function band(lib:string,scroll:number):{place:Band;pixels:Uint8Array} {
  const buffer=nativeBackends(lib).bytes(page,JSON.stringify({op:"render",checks:false,cpu:true,layers:true,binary:true,shell:shell(scroll),url:"file:///cull.html"}),W,H);
  const {head,sections}=unpackAnswer(buffer);
  if(head.error)throw new Error(String(head.error));
  const place=head.layers as Band;
  const scene=head.page as Record<string,unknown>;
  assert(typeof scene.pixelsSection==="number",`page pixels: ${Object.keys(scene)}`);
  const [offset,length]=sections[scene.pixelsSection as number];
  return {place,pixels:new Uint8Array(buffer,offset,length)};
}

Deno.test({name:"a scroll inside the band shows what a fresh band shows",ignore:noLibrary,sanitizeResources:false,sanitizeOps:false,fn:async()=>{
  for(const s1 of [900,1500]){
    const first=band(library,s1);
    const p=first.place;
    assert(p.keepTo>p.keepFrom+200,`keep range at ${s1}: ${JSON.stringify(p)}`);
    for(const s2 of [p.keepFrom+7,Math.floor((p.keepFrom+p.keepTo)/2)+3,p.keepTo-5]){
      assert(s2-p.bandTop+p.view<=p.bandHeight,`scroll ${s2} is inside the band of ${s1}`);
      const fresh=band(library,s2);
      const q=fresh.place;
      let differ=0;
      for(let r=0;r<p.view;r++){
        const a=(s2-p.bandTop+r)*W*4,b=(s2-q.bandTop+r)*W*4;
        for(let i=0;i<W*4;i++)if(first.pixels[a+i]!==fresh.pixels[b+i]){differ++;break;}
      }
      assert.equal(differ,0,`rows that differ, band of ${s1} read at ${s2} against a fresh band at ${s2} (${JSON.stringify(q)})`);
    }
  }
}});

// Opacity 0, then 0.5, then 0 again, in three frames of one engine session, of a ring of arcs and
// of a group: the frames with opacity 0 skip both (`paintsNothing`). CPU pixels of each frame
// against a fresh session of the same frame, and the opacity-0 frames against the page without
// the two (a page with no skip). With `layers:true` and without. (`cpu:true` answers come from the
// plain compile; the kept compile with the same steps is `partial_frame_test.ts`, "skipped
// primitives through the kept compile", bytes against `retained:false`.)
const fadePage=(a:number|null)=>`<!doctype html><body style="margin:0"><svg width="${W}" height="${H}">`+
  `<rect x="20" y="20" width="200" height="120" fill="#c0e0c0"/>`+
  (a===null?"":`<path d="${ring(200,200,120,70)}" fill="#3060c0" stroke="#c03030" stroke-width="9" opacity="${a}"/>`+
    `<g opacity="${a}"><circle cx="420" cy="260" r="60" fill="#c09030"/><rect x="380" y="380" width="90" height="40" fill="#303030"/></g>`)+
  `</svg></body>`;
function frame(session:ReturnType<typeof nativeBackends>,html:string,layers:boolean):Uint8Array {
  const request:Record<string,unknown>={op:"render",checks:false,cpu:true,binary:true,url:"file:///fade.html"};
  if(layers){request.layers=true;request.shell=shell(0);}
  const buffer=session.bytes(html,JSON.stringify(request),W,H);
  const {head,sections}=unpackAnswer(buffer);
  if(head.error)throw new Error(String(head.error));
  const scene=(head.page??head) as Record<string,unknown>;
  const [offset,length]=sections[scene.pixelsSection as number];
  return new Uint8Array(buffer,offset,length).slice();
}
const differ=(a:Uint8Array,b:Uint8Array)=>{let n=0;for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])n++;return n+Math.abs(a.length-b.length);};

Deno.test({name:"opacity 0, 0.5, 0 in one session: the pixels of a session with no skip",ignore:noLibrary,sanitizeResources:false,sanitizeOps:false,fn:()=>{
  for(const layers of [true,false]){
    const session=nativeBackends(library,true);
    const shown:Uint8Array[]=[];
    for(const a of [0,0.5,0]){
      const pixels=frame(session,fadePage(a),layers);
      shown.push(pixels);
      assert.equal(differ(pixels,frame(nativeBackends(library,true),fadePage(a),layers)),0,`opacity ${a}, layers ${layers}: against a fresh session`);
      if(a===0)assert.equal(differ(pixels,frame(nativeBackends(library,true),fadePage(null),layers)),0,`opacity 0, layers ${layers}: against the page without them`);
    }
    assert.ok(differ(shown[0],shown[1])>1000,`opacity 0.5 is drawn (layers ${layers})`);
  }
}});

// Hit testing reads the scene before `WebPaint.cull` (`WebHit.sceneOf` of `Laid.scene`): a shape of
// opacity 0 is still the target of a pointer on it (SVG 2 §15.6, `visiblePainted` counts a fill of
// opacity 0 as painted); a shape with `visibility:hidden` is not.
Deno.test({name:"a shape of opacity 0 is still hit",ignore:noLibrary,sanitizeResources:false,sanitizeOps:false,fn:async()=>{
  const engine=await loadHTML(library);
  const page=`<!doctype html><body style="margin:0"><svg id=s width="400" height="200" style="display:block">`+
    `<rect id=z x="20" y="20" width="100" height="100" fill="red" opacity="0"/>`+
    `<g opacity="0"><circle id=c cx="200" cy="70" r="40" fill="blue"/></g>`+
    `<rect id=h x="280" y="20" width="100" height="100" fill="red" visibility="hidden"/></svg></body>`;
  const at=(x:number,y:number)=>engine.pointerAt(page,W,H,{url:"file:///hit.html",x,y}).node;
  const svg=at(150,170);
  assert.equal(typeof svg,"number");
  assert.notEqual(at(70,70),svg,"the opacity-0 rectangle is the target");
  assert.notEqual(at(200,70),svg,"the circle in the group of opacity 0 is the target");
  assert.notEqual(at(70,70),at(200,70));
  assert.equal(at(330,70),svg,"the hidden rectangle is not the target");
}});
