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
import {nativeBackends,unpackAnswer} from "./native_html_engine.ts";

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
