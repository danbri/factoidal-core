// The browser loop for a web page. It matches run_html.ts, the native loop: the
// shell, history and every decision are Lean values and Lean calls.
// It runs in a worker, or on the page's own thread where a worker can not start:
// an iframe sandbox without allow-same-origin has an opaque origin, and the worker
// constructor refuses that (Foafos guests). `post` is the only way out of the loop.
let post=(message,transfer)=>self.postMessage(message,transfer);
// Bookmarks, history and settings in this browser's IndexedDB, in the resource format Lean
// decides for the native browser's local pod (browser-state.mjs, WebState.lean).
import {createBrowserState,indexedDbStore,memoryStore,stateAvailable} from './browser-state.mjs';
// Where a link or an address goes: the built-in engine's shellRoute operation. If the engine
// does not provide it, routing is unavailable; the host has no JavaScript fallback.
import {createRouter} from './link-route.mjs';
// The steps every host takes for a page (the sheets to fetch, the layout fields of each request,
// the answer to a script fetch): one module for the Hub, the window, Textnaut and the WPT runner.
import {loadStyleSheets,pageLayoutFields,fetchedAnswer,rawOverFetch,takeTurn,loadImports,scriptSessionGone,scrollLimitOf,turnSliceSteps,startSliceSteps,scriptsFirst} from './page-load.mjs';
import {gateConsole} from './log-gate.mjs';
import {fetchOutside} from './copies.mjs';
// The worker's console lines go through the log gate (log-gate.mjs): a flood is summarised and named.
const logGate=gateConsole(console,{name:'foafnaut'});
let browserState,stateReason='starting';
const statePages=['foafnaut://bookmarks','foafnaut://history'];
// Liberal mode (WebAccept.lean, the Settings checkbox "Be liberal in what we accept"), the
// default (owner, 2026-11-09): a page is prepared with liberal:true; the built-in engine skips
// what it may skip and says so in the console. ?strict=1 (the checks) is strict, whatever the
// saved setting says.
let liberal=true,strictParam=false;
// The console of each page (foafnaut://console, WebConsole.lean): what its scripts wrote, and
// System entries: Lean's diagnostics, refusals and fetches that failed. Lean writes the page.
const consoleURL='foafnaut://console',MAX_CONSOLE=1000;
function addEntries(page,list){
  if(!page)return;
  page.console??=[];page.consoleKeys??=new Set();
  for(const entry of list){
    if(page.console.length>=MAX_CONSOLE)return;
    if(entry.source==='System'){const key=JSON.stringify([entry.feature,entry.where,entry.message]);if(page.consoleKeys.has(key))continue;page.consoleKeys.add(key);}
    page.console.push(entry);
  }
}
// Lean puts the skips in a render answer when asked (diagnostics:true): the first frame of a page only.
const noteDiagnostics=(page,answer)=>{if(page)page.diagnosticsSeen=true;if(Array.isArray(answer?.diagnostics))addEntries(page,answer.diagnostics);};
const inWorker=typeof WorkerGlobalScope!=='undefined'&&self instanceof WorkerGlobalScope;
const pagesBase=new URL('./pages/',import.meta.url).href,siteOrigin=new URL(import.meta.url).origin;
// Home is the light start page (start.html, shared with Textnaut; owner 2026-11-15), not the demo index.
const homeURL=pagesBase+'start.html',settingsURL=pagesBase+'settings.html';
// The site this browser loads pages from: other sites go to the host browser.
const site={origin:siteOrigin,pages:pagesBase,files:false};
const router=createRouter(request=>call('',request));
let module,createSession,renderOffscreen,session,createSurface,hashPixels,surface,surfaceCanvas,checkMode=false,statsMode=false;
// The two-layer view (issue 1268, layers.mjs): undefined until the first render with a canvas
// says whether this engine answers layers:true; false for an engine that answers one frame.
// `current` is the band on screen and the state it was made for; a scroll inside its keep
// range only moves the composite.
let layered,layerSurface,current,shownOffset=0,shiftPending=false,prefetched,motion,bandMs=100,prefetchTimer;
// No WebGPU (no navigator.gpu, or no adapter) and an engine that draws on the CPU (op cpuInfo,
// asked once): every frame is Lean's CPU pixels, copied (layers.mjs createCpuLayerSurface).
let cpuMode=false;
async function gpuAdapter(){try{return !!navigator.gpu&&!!(await navigator.gpu.requestAdapter());}catch{return false;}}
function cpuEngine(){
  if(typeof module?._web_document_call_bin!=='function')return false;
  try{return call('',{op:'cpuInfo'}).engine==='cpu';}catch{return false;}
}
/** The layer surface for this worker: WebGPU, or Lean's CPU pixels when there is no GPU. */
const layerSurfaceFor=async()=>cpuMode?L.createCpuLayerSurface(surfaceCanvas):L.createLayerSurface(surfaceCanvas,{check:checkMode,waitForGpu:statsMode});
// layers.mjs, imported beside the engine (a static import would hold this script back
// until it and the plan engine it imports had loaded).
let L;const layersModule=import('./layers.mjs');layersModule.catch(()=>{});
// A band is asked for when a scroll needs one. A page's first frame, and a frame after a change
// that is not a scroll, is one Lean frame, which costs about half a band; the band for it is
// made when the page is idle.
let bandWanted=false,bandTimer;
// A band on its way to the screen: Lean has made it and the GPU is drawing it. A scroll that
// comes meanwhile is measured against it, not against the band it replaces.
let incoming;
let firstFrameSeen;const firstFrame=new Promise(resolve=>{firstFrameSeen=resolve;});
// Input that arrives before the engine is ready, and moves and scrolls that arrive while a
// frame builds, wait here. Every press, release, key, text and command is applied in the
// order it arrived; only moves and scrolls are merged.
let ready=false,currentStamp,pendingStamp,pendingMove,pendingScroll,flushPort;
const early=[];
// systemDark: the host page's prefers-color-scheme; the default theme follows it (WebShell.themeOf).
let systemDark=false;
let width=800,height=600,scale=1,theme='next',percent=200,pages=1,pinchBase,pinchMax=1000;
// The folding chrome (owner, 2026-11-08). With the classic UI (the default) the chrome is
// always full. Off, a scroll down first folds the chrome, up to the strip with the domain,
// and a scroll up first unfolds it: the rows the chrome gives up or takes back come out of
// the scroll, so the page follows the finger. Lean draws the chrome at every fold
// (WebShell.nodes with `collapse`); the host only keeps the folded rows (`folded`, backing
// pixels) and sends the fold in percent. An engine that does not answer shellInfo keeps
// the classic chrome (issue 1274).
let classicUI=true,folded=0,engineFolds,foldRowsKey='',foldRowsValue=0,chromeRenders=0;
// The address bar's text, cursor, selection and undo step: a Lean value (WebShell.editJson).
const showURL=url=>({address:url,cursor:url.length,anchor:url.length,undo:null,redo:null,typing:false});
let field=showURL(''),focused=false,loading=false,scroll=0,active=0;
let doc,history,frame,home,checked,dirty=false,drawing=false,serial=0,ticking=false;
const tabs=[];
// Loading (issue 1268): the engine's own WebAssembly module, its fonts and the first pages are
// fetched as soon as this script runs, side by side, and the module compiles while it downloads.
// Before, each waited for the one before it: on a slow phone network the engine started about
// four seconds later, and the fonts and pages came one after another after it.
const runtimeBase=new URL('../html-webgpu/runtime/',import.meta.url);
const phases={workerStart:performance.timeOrigin+performance.now()};
const phase=name=>{phases[name]??=performance.timeOrigin+performance.now();};
let phasesPosted=false;
const preloaded=new Map();
function fetchEarly(url,kind){
  if(!preloaded.has(url)){const p=fetch(url).then(r=>{if(!r.ok)throw Error(`HTTP ${r.status}`);return kind==='text'?r.arrayBuffer().then(b=>({url:r.url||url,bytes:new Uint8Array(b),contentType:r.headers.get('content-type')??''})):r.arrayBuffer();});p.catch(()=>{});preloaded.set(url,p);}
  return preloaded.get(url);
}
// The engine's module (web-render.wasm): streaming compile, else a compile of the bytes.
const engineCompiled=(async()=>{
  const url=new URL('web-render.wasm',runtimeBase);
  try{if(typeof WebAssembly.compileStreaming==='function')return await WebAssembly.compileStreaming(fetch(url,{credentials:'same-origin'}));}
  catch(error){console.warn('foafnaut: streaming compile failed, compiling the bytes:',String(error));}
  const response=await fetch(url,{credentials:'same-origin'});
  if(!response.ok)throw Error(`HTTP ${response.status}`);
  return WebAssembly.compile(await response.arrayBuffer());
})().then(compiled=>{phase('engineCompiled');return compiled;});
engineCompiled.catch(()=>{});
const runtimeModules=[import('../html-webgpu/runtime/web-render.mjs'),import('../html-webgpu/runtime/gpu-transport.mjs')];
for(const p of runtimeModules)p.catch(()=>{});
// The plan engine's module goes into the HTTP cache now; its own loader reads it at the first draw.
fetch(new URL('render-plan.wasm',runtimeBase),{credentials:'same-origin'}).then(r=>r.arrayBuffer()).catch(()=>{});
const notoSans='./fonts/noto-sans/NotoSans-Regular.ttf';
fetchEarly(new URL(notoSans,import.meta.url).href,'bytes');
// Fonts after Noto Sans, for the characters it lacks (fallback-fonts.mjs, made by
// labs/demos/foafnaut/fallback_fonts.py): scripts, maths, and CJK in slices. Each is fetched
// only for a page with a character that it adds, so a page of Latin text fetches none, and a
// line of Japanese fetches the kana and common Han slices (about 1.1 MB), not all of CJK.
// Lean picks the font for each character.
const fontCoverage=import('./font-coverage.mjs');
fontCoverage.catch(()=>{});
const coverageFiles=new Map();
function coverage(path){
  const url=new URL(path,import.meta.url).href;
  if(!coverageFiles.has(url)){const p=fetch(url).then(r=>{if(!r.ok)throw Error(`HTTP ${r.status}`);return r.json();});p.catch(()=>{});coverageFiles.set(url,p);}
  return coverageFiles.get(url);
}
// The fallback fonts that a page needs and the engine does not hold yet. Their files start
// to come at once.
const heldFallbacks=new Set();
// How long a page waits for its fallback fonts before it is laid out without the late ones.
const fallbackWait=600;
async function fontsWanted(source){
  const wanted=await (await fontCoverage).fontsFor(source,coverage,heldFallbacks);
  for(const font of wanted)fontFile(font.path).catch(()=>{});
  return wanted;
}
fetchEarly(homeURL,'text');
const pageURL=page=>page&&/^[a-z0-9-]+\.(html|xml)$/.test(page)?pagesBase+page:undefined;
// Lean calls made, for ?stats=1 and the tests: a scroll inside a band makes none.
let leanCalls=0,leanRenders=0;
function call(source,options,w=1,h=1,counted=true){
  if(counted)leanCalls++;
  const pointer=module.ccall('web_document_call','number',['string','string','number','number'],[source,JSON.stringify(options),w,h]);
  if(!pointer)throw Error('Lean engine allocation failed');
  try{const result=JSON.parse(module.UTF8ToString(pointer));if(result?.error)throw Error(result.error);return result;}
  finally{module.ccall('web_render_free',null,['number'],[pointer]);}
}
const shell=()=>({tabs:tabs.map((tab,i)=>{const page=i===active?doc:tab.doc;return {title:page?.title??'',...(page?.icon?{icon:page.icon}:{})};}),active,...field,focused,
  canBack:history.canBack,canForward:history.canForward,loading,scale,theme,...(systemDark?{dark:true}:{}),pages,scroll,
  ...(folding()?{collapsible:true,collapse:foldPercent()}:{}),...(swipeHint?{swipe:swipeHint}:{}),...scriptMarker()});
/** This engine draws a folding chrome: it answers shellInfo with the op chromeLayer. */
// The text size of the settings page (WebSelection.textZoom, op textZoom): Lean answers the
// zoom for foafnaut://zoom/up, /down, /reset and /PERCENT, and the text size the reader sees,
// on a screen of this pixel ratio (zoomUnit: device pixels for each CSS pixel, in percent).
// An engine without the op (asked once) keeps the zoom of before: a number is the zoom, and
// up, down and reset are window commands 1, 2 and 3 (Lean's zoom in, out and reset).
let zoomOps;
const zoomUnit=()=>Math.round(scale*100);
function textZoom(argument=''){
  if(zoomOps===false||!module)return undefined;
  try{const answer=call('',{op:'textZoom',zoom:argument,textScalePercent:percent,zoomUnit:zoomUnit()});
    if(typeof answer.shown!=='number')throw Error('no text size');zoomOps=true;return answer;}
  catch{zoomOps=false;return undefined;}
}
/** A new zoom: drawn, kept in the browser state, and shown on the settings page. */
function zoomTo(next){
  if(next===percent)return;
  percent=next;request();zoomKept();
}
function zoomKept(){
  browserState?.settings({textZoom:percent}).catch(()=>{});
  if(doc?.url===settingsURL)navigate(settingsURL,false);
}
function zoomCommand(argument){
  // :zoom with no size opens the settings page, where the text size is.
  if(!argument){navigate(settingsURL);return;}
  const answer=textZoom(argument);
  if(answer)zoomTo(answer.textScalePercent);
  else if(/^[0-9]+$/.test(argument))zoomTo(Math.max(50,Number(argument)));
  else if(['up','down','reset'].includes(argument))command(['up','down','reset'].indexOf(argument)+1);
}
function canFold(){
  if(engineFolds===undefined){
    try{const answer=call('',{op:'shellInfo',shell:{scale},width});engineFolds=answer.collapse===true&&(answer.ops??[]).includes('chromeLayer');}
    catch{engineFolds=false;}
  }
  return engineFolds;
}
const folding=()=>!classicUI&&canFold();
/** The rows the chrome gives up when it folds all the way, from Lean (shellInfo). */
function foldRows(){
  const key=`${width}|${scale}`;
  if(key!==foldRowsKey){
    try{const answer=call('',{op:'shellInfo',shell:{scale},width});foldRowsValue=Math.max(0,answer.full-answer.strip);}catch{foldRowsValue=0;}
    foldRowsKey=key;
  }
  return foldRowsValue;
}
const foldPercent=()=>{const rows=foldRows();return rows?Math.max(0,Math.min(100,Math.round(100*folded/rows))):0;};
/** Unfold the chrome (a new page, the address bar, a tap on the strip). */
function unfold(){
  if(!folded)return;
  folded=0;
  if(canShift()){shiftPending=true;if(!drawing)draw();}else request();
}
const push=(state,url)=>call('',{op:'historyPush',history:state,url});
const refusal=(url,message)=>{
  const text=value=>String(value).replace(/&/g,'&amp;').replace(/</g,'&lt;');
  message=String(message).replace(/^(Error: )?Lean HTML: /,'');
  // syntax html: the refusal of an .xml address is still this HTML page.
  const page={url,title:'Page refused',syntax:'html',source:`<!doctype html><html lang="en"><head><meta charset="utf-8"><title>Page refused</title></head><body><h1>This page can not be shown</h1><p>${text(url)}</p><p>${text(message)}</p></body></html>`};
  addEntries(page,[{source:'System',severity:'error',feature:'page',where:url,message:String(message),action:'page refused'}]);
  return page;
};
// Lean sends the storage floats as the bytes the GPU reads. This only decodes them.
function frameFloats(frame){
  if(typeof frame.dataBase64!=='string')return frame;
  const text=atob(frame.dataBase64),bytes=new Uint8Array(text.length);
  for(let i=0;i<text.length;i++)bytes[i]=text.charCodeAt(i);
  frame.data=new Float32Array(bytes.buffer);delete frame.dataBase64;
  return frame;
}
// A render as bytes (issue 1268): a JSON head and the storage floats and tile words as
// raw sections (WebDocument.packAnswer), with no Base64. A runtime with no such export
// answers JSON text with Base64.
const textDecoder=new TextDecoder();
function render(source,options,w,h,chromeOnly=false,counted=true){
  if(counted){leanCalls++;if(chromeOnly)chromeRenders++;else leanRenders++;}
  // With no GPU, Lean also draws each scene on the CPU (cpuInfo, SVGRaster).
  if(cpuMode)options={...options,cpu:true};
  if(typeof module._web_document_call_bin!=='function')return frameFloats(call(source,options,w,h,counted));
  const pointer=module.ccall('web_document_call_bin','number',['string','string','number','number','number'],[source,JSON.stringify(options),w,h,0]);
  if(!pointer)throw Error('Lean engine allocation failed');
  let buffer;
  try{const heap=module.HEAPU8;buffer=heap.slice(pointer,pointer+new DataView(heap.buffer,pointer,4).getUint32(0,true)).buffer;}
  finally{module.ccall('web_render_free',null,['number'],[pointer]);}
  const view=new DataView(buffer),headSize=view.getUint32(4,true),count=view.getUint32(8,true);
  let offset=12+4*count;
  const frame=JSON.parse(textDecoder.decode(new Uint8Array(buffer,offset,headSize)));
  if(frame?.error)throw Error(frame.error);
  offset+=headSize;
  const sections=[];
  for(let i=0;i<count;i++){const length=view.getUint32(12+4*i,true);sections.push([offset,length]);offset+=(length+3)&~3;}
  // A render with layers has a scene for the chrome and one for the page band, each with its sections.
  for(const scene of [frame,frame.page,frame.chrome]){
    if(!scene||typeof scene!=='object')continue;
    if(typeof scene.dataSection==='number'){const [o,l]=sections[scene.dataSection];scene.data=new Float32Array(buffer,o,l/4);delete scene.dataSection;}
    if(typeof scene.tilesSection==='number'){const [o,l]=sections[scene.tilesSection];scene.tiles=new Uint32Array(buffer,o,l/4);delete scene.tilesSection;}
    if(typeof scene.pixelsSection==='number'){const [o,l]=sections[scene.pixelsSection];scene.pixels=new Uint8Array(buffer,o,l);delete scene.pixelsSection;}
  }
  return frame;
}
// A font file into the engine. As bytes it goes into the engine's heap: a font above about
// 3 MB does not fit as a Base64 string, which Wasm copies onto its 4 MB stack. A runtime
// with no such export takes Base64 in the JSON request. fallback adds the font after the
// fonts the engine holds, for the characters they lack; otherwise it replaces them.
//
// The bytes call gained its fallback argument after it was first published, and a Wasm
// engine built with assertions aborts when a call has the wrong number of arguments. The
// page cannot read the count from the export, so it uses bytes only once an answer has shown
// that the engine holds several fonts (fonts in the answer): such an engine takes five.
let fontBytesTakeFallback=false;
// fallback 'web': a web font of the page (@font-face), held apart by SHA-256 (WebDocument.loadWebFont).
function fontLoad(bytes,family,sha,fallback=false){
  if(!fontBytesTakeFallback||typeof module._web_document_font_call_bin!=='function'||typeof module._malloc!=='function'){
    let text='';
    for(let i=0;i<bytes.length;i+=32768)text+=String.fromCharCode(...bytes.subarray(i,i+32768));
    return call('',{op:'fontLoad',fontBase64:btoa(text),fontFamily:family,fontSha256:sha,...(fallback==='serif'?{serif:true}:fallback==='mono'?{mono:true}:fallback==='web'?{webFont:true}:fallback?{fallback:true}:{})});
  }
  const input=module._malloc(Math.max(1,bytes.length));
  if(!input)throw Error('Lean engine allocation failed');
  try{
    module.HEAPU8.set(bytes,input);
    const pointer=module.ccall('web_document_font_call_bin','number',['number','number','string','string','number'],[input,bytes.length,family,sha,fallback==='mono'?4:fallback==='serif'?3:fallback==='web'?2:fallback?1:0]);
    if(!pointer)throw Error('Lean engine allocation failed');
    try{const result=JSON.parse(module.UTF8ToString(pointer));if(result?.error)throw Error(result.error);return result;}
    finally{module.ccall('web_render_free',null,['number'],[pointer]);}
  }finally{module._free(input);}
}
async function fontFile(path){
  const bytes=new Uint8Array(await fetchEarly(new URL(path,import.meta.url).href,'bytes'));
  const sha=[...new Uint8Array(await crypto.subtle.digest('SHA-256',bytes))].map(b=>b.toString(16).padStart(2,'0')).join('');
  return {bytes,sha};
}
// Noto Sans is the default face. Lean reads and shapes it; if it does not load, the
// page stays in the bitmap face. Fallback fonts need an engine that takes fonts as
// bytes: an older one would read a fallback font as a replacement.
async function loadFont(){
  try{
    const {bytes,sha}=await fontFile(notoSans);
    const primary=fontLoad(bytes,'Noto Sans',sha);
    // Only an engine that holds several fonts answers with `fonts` (the count held). An older
    // engine would take a fallback font as a replacement for Noto Sans, or abort on the
    // fallback argument: on 2026-11-07 the published engine did both (issue 1274).
    if(typeof primary?.fonts==='number')fontBytesTakeFallback=true;
  }catch(error){console.warn('foafnaut: bitmap font, because Noto Sans did not load:',String(error));}
}
// The serif face (labs/demos/foafnaut/serif_font.ts): `serif` and the initial font-family
// draw with Liberation Serif, as browsers draw them with a Times-like face. Lean decides which
// text is serif. The file is fetched at boot beside the engine (fetchEarly, below) and goes into
// Lean (fontLoad mode 3) as soon as the engine holds Noto Sans, so the first layout of a serif
// page already has it and is final. A render that answered wantsSerif before the face was in
// (a slow fetch) is drawn again when it is.
const serifFont='./fonts/liberation-serif/LiberationSerif-Regular.ttf';
fetchEarly(new URL(serifFont,import.meta.url).href,'bytes');
let serifLoading,serifWanted=false;
function wantSerif(){serifWanted=true;giveSerif();}
function giveSerif(){
  if(serifLoading)return;
  const start=performance.now();
  serifLoading=fontFile(serifFont).then(({bytes,sha})=>{
    fontLoad(bytes,'Liberation Serif',sha,'serif');
    console.info(`foafnaut: serif face in ${Math.round(performance.now()-start)} ms`);
    if(serifWanted)request();
  }).catch(error=>console.warn('foafnaut: no serif face, serif text stays in Noto Sans:',String(error?.message??error)));
}
// The monospace face (serif_font.ts): `monospace` text (pre, code, kbd, samp) draws with
// Liberation Mono. It is fetched only when a render answers wantsMono, which only an engine that
// holds the face in mode 4 says, so an older published engine never gets mode 4. The page is
// then drawn again with the face.
const monoFont='./fonts/liberation-mono/LiberationMono-Regular.ttf';
let monoLoading;
function wantMono(){
  if(monoLoading)return;
  const start=performance.now();
  monoLoading=fontFile(monoFont).then(({bytes,sha})=>{
    fontLoad(bytes,'Liberation Mono',sha,'mono');
    console.info(`foafnaut: monospace face in ${Math.round(performance.now()-start)} ms`);
    request();
  }).catch(error=>console.warn('foafnaut: no monospace face, monospace text stays in Noto Sans:',String(error?.message??error)));
}
// The fallback fonts a page needs, into the engine. Those that come within `wait` ms go in
// before the page is laid out; the rest go in together when they have all come, and the
// page is drawn again then. Each font load starts Lean's word memo again, so they go in at once.
// An engine that holds one font would take a fallback font as a replacement (issue 1274).
async function loadFallbackFonts(source,wait){
  if(!fontBytesTakeFallback)return;
  let wanted;
  try{wanted=await fontsWanted(source);}catch(error){console.warn('foafnaut: no fallback font table:',String(error));return;}
  if(!wanted.length)return;
  for(const font of wanted)heldFallbacks.add(font.family);
  const files=wanted.map(font=>fontFile(font.path).then(file=>({...file,font}),error=>({error,font})));
  const settled=[];
  files.forEach((p,i)=>p.then(file=>{settled[i]=file;}));
  const all=Promise.all(files);
  const late=Symbol();
  const early=await Promise.race([all,new Promise(r=>setTimeout(r,wait,late))]);
  const put=list=>{
    for(const file of list){
      if(file.error){console.warn(`foafnaut: no ${file.font.family}:`,String(file.error));heldFallbacks.delete(file.font.family);continue;}
      try{fontLoad(file.bytes,file.font.family,file.sha,true);}catch(error){console.warn(`foafnaut: no ${file.font.family}:`,String(error));}
    }
  };
  if(early!==late){put(early);return;}
  // In order: those that have come now, the rest when all have come.
  const now=settled.filter(Boolean);put(now);
  all.then(list=>{put(list.filter(file=>!now.includes(file)));if(doc){current=undefined;prefetched=undefined;request();}});
}
// A page's bytes become text in Lean (web_document_decode_call_bin, WebDocument.decodeBin: the
// BOM, the HTTP charset, the page's meta declaration, else UTF-8 for UTF-8 bytes and
// windows-1252 otherwise). An engine from before that export reads UTF-8.
// Pages that declare no encoding: the setting ('' detect) and the browser's language
// (navigator.language), which Lean maps by HTML §13.2.3.2's table of suggested defaults.
let encodingSetting='';const systemLocale=self.navigator?.language??'';
// The search engine chosen in Settings (WebRoute.searchSetting): '' until the person picks one;
// until then words typed in the address bar open the browser's own search page.
let searchSetting='';
function decodePage(bytes,contentType){
  if(module&&typeof module._web_document_decode_call_bin==='function'&&typeof module._malloc==='function'){
    const two=typeof module._web_document_decode2_call_bin==='function';
    const input=module._malloc(Math.max(1,bytes.length));
    if(input)try{
      module.HEAPU8.set(bytes,input);
      const pointer=two
        ?module.ccall('web_document_decode2_call_bin','number',['number','number','string','string','string'],[input,bytes.length,contentType,encodingSetting,systemLocale])
        :module.ccall('web_document_decode_call_bin','number',['number','number','string'],[input,bytes.length,contentType]);
      if(pointer)try{const answer=module.UTF8ToString(pointer),i=answer.indexOf('\n');return {encoding:answer.slice(0,i),source:answer.slice(i+1)};}
      finally{module.ccall('web_render_free',null,['number'],[pointer]);}
    }finally{module._free(input);}
  }
  return {source:textDecoder.decode(bytes)};
}
// `page`: an HTML page (HTML encoding sniffing); otherwise the bytes are UTF-8 (scripts, XSLT, Turtle).
async function fetchText(url,page=false){
  // A page fetched early is used once; a reload fetches it again.
  let got;
  if(preloaded.has(url)){const page=preloaded.get(url);preloaded.delete(url);try{got=await page;}catch{/* fetch it again */}}
  if(!got&&offSite(url)){got=await fetchOutside(url);if(!got)throw Object.assign(Error('another site that this page may not read'),{outside:true});}
  if(!got){const response=await fetch(url);if(!response.ok)throw Error(`HTTP ${response.status}`);
    got={url:response.url||url,bytes:new Uint8Array(await response.arrayBuffer()),contentType:response.headers.get('content-type')??''};}
  return {url:got.url,...(got.copy?{copy:got.copy}:{}),...(page?decodePage(got.bytes,got.contentType):{source:textDecoder.decode(got.bytes)})};
}
// The settings page has the checkbox of the classic UI where it says <!--foafnaut:classic-ui-->,
// in the state of now. Lean draws it as it draws the rest of the page.
const classicMark='<!--foafnaut:classic-ui-->',sizeMark='<!--foafnaut:text-size-->';
function settingsSource(source){
  // The text size now, in big type, as the heading of its controls (the page's sample line
  // is 16 CSS pixels, a usual browser's body text, so it is at that size).
  if(source.includes(sizeMark)){
    const size=textZoom();
    source=source.replace(sizeMark,size
      ?`<h2 class="size">Text size: ${size.shown}%</h2>`
      :'<h2>Text size</h2><p>The engine this page loaded is older: these sizes are of the text for each device pixel, and A+ and A\u2212 step by a tenth. The next engine release counts them as a usual browser does.</p>');
  }
  // Liberal mode: the checkbox, in the state of now. Lean draws it as the rest of the page.
  const liberalBox=`<span class="box">${liberal?'<span class="tick"></span>':''}</span>`;
  source=source.replace('<!--foafnaut:liberal-->',`<p class="check"><a href="foafnaut://liberal/${liberal?'off':'on'}">${liberalBox} Be liberal in what we accept</a></p>`+
    '<p>On (the default): a page with a feature this browser does not support is drawn without it (a module script, a stylesheet it did not load, a media condition or inline SVG it can not read), and the console (:console, or Control-Alt-J) lists what was skipped. Off: strict, such a page is refused.</p>');
  // Sound: the browser in this page has no audio output of its own (the Wasm build), so a page's
  // real-time AudioContext is refused here; the Foafnaut window has the switch of
  // --dangerously-permit-audio in this place.
  source=source.replace('<!--foafnaut:permit-audio-->','<p>The browser in this page has no audio output of its own: a page\'s AudioContext is refused here (NotSupportedError). In the Foafnaut window, this section has the switch that lets pages start sound before you use them.</p>');
  if(!source.includes(classicMark))return source;
  const box=`<span class="box">${classicUI?'<span class="tick"></span>':''}</span>`;
  const row=canFold()
    ?`<p class="check"><a href="foafnaut://classic/${classicUI?'off':'on'}">${box} Classic browser UI</a></p>`+
      `<p>On: the whole chrome stays at the top. Off: scrolling down folds it away to the site's name at the very top, and scrolling up brings it back.</p>`
    :`<p class="check">${box} Classic browser UI</p><p>The engine this page loaded is older and always shows the whole chrome. The next engine release can fold it as you scroll.</p>`;
  source=source.replace(classicMark,row);
  // The page script rows, as Lean makes them for the setting (scriptChoices); an engine
  // from before the op keeps the static links.
  const open='<!--foafnaut:scripts-->',close='<!--/foafnaut:scripts-->',i=source.indexOf(open),j=source.indexOf(close);
  if(planOp&&i>=0&&j>i)try{source=source.slice(0,i+open.length)+call('',{op:'scriptChoices',setting:scriptSetting,host:scriptHost}).html+source.slice(j);}catch{planOp=false;}
  // The default encoding section, as Lean makes it for the setting and the browser's language;
  // an engine from before the op keeps the static links.
  const eOpen='<!--foafnaut:encoding-->',eClose='<!--/foafnaut:encoding-->',ei=source.indexOf(eOpen),ej=source.indexOf(eClose);
  if(ei>=0&&ej>ei)try{source=source.slice(0,ei+eOpen.length)+call('',{op:'encodingChoices',setting:encodingSetting,locale:systemLocale}).html+source.slice(ej);}catch{/* the static links */}
  // The search engine section (none chosen by default); an engine from before the op keeps the static text.
  const sOpen='<!--foafnaut:search-->',sClose='<!--/foafnaut:search-->',si=source.indexOf(sOpen),sj=source.indexOf(sClose);
  if(si>=0&&sj>si)try{source=source.slice(0,si+sOpen.length)+call('',{op:'searchChoices',setting:searchSetting}).html+source.slice(sj);}catch{/* the static text */}
  return source;
}
// A text resource of this site (a linked style sheet): another origin is read only from the
// Hub's copies (copies.mjs), which fetchText does.
const siteText=url=>fetchText(url);
// An address of another site: the Hub has only its copies of it (copies.mjs).
const offSite=url=>{try{const u=new URL(url);return /^https?:$/.test(u.protocol)&&u.origin!==siteOrigin;}catch{return false;}};
/** The bytes of an image, font or icon at `url`: this site's, or a Hub copy's; else undefined. */
async function resourceBytes(url,limit){
  if(offSite(url))return (await fetchOutside(url))?.bytes;
  const response=await fetch(url);if(!response.ok)return undefined;
  if(limit&&Number(response.headers.get('content-length')??0)>limit){response.body?.cancel();return undefined;}
  return new Uint8Array(await response.arrayBuffer());
}
async function prepare(url){
  const page=await fetchText(url,true);
  if(url===settingsURL)page.source=settingsSource(page.source);
  const sources=[{kind:'Source',url:page.url,source:page.source}];
  const sheet=call(page.source,{op:'xmlStylesheet',url:page.url});
  if(sheet.url){
    const xsl=await fetchText(sheet.url);
    const made=call(page.source,{op:'xslt',url:page.url,stylesheet:xsl.source,stylesheetURL:xsl.url});
    // The result's syntax (HTML for the output methods html and text): every request carries it (pageLayoutFields).
    page.source=made.source;if(made.syntax)page.syntax=made.syntax;
    sources[0].kind='XML source';
    sources.push({kind:'XSLT source',url:xsl.url,source:xsl.source},{kind:'Generated page',url:page.url,source:page.source});
  }
  await loadFallbackFonts(page.source,fallbackWait);
  const facts=call(page.source,{op:'inspect',url:page.url,...(page.syntax?{syntax:page.syntax}:{}),...(liberal?{liberal:true}:{})});
  const images=await pageImages(facts.images);
  // The linked style sheets Lean listed, as the window fetches them (page-load.mjs): from this
  // site only, as the page's images and fonts are. One that is not read goes to Lean as a
  // failure with its reason; Lean draws the page without it and says so in the console.
  const sheets=await loadStyleSheets(facts.stylesheets,siteText);
  for(const r of sheets.resources)sources.push({kind:'Style sheet',url:r.url,source:r.source});
  // The sheets those sheets import (page-load.mjs loadImports): named by Lean, read from this
  // site as the linked ones are.
  let sheetsFacts;
  const imported=await loadImports(list=>(sheetsFacts=call(page.source,{op:'inspect',url:page.url,...(page.syntax?{syntax:page.syntax}:{}),...(liberal?{liberal:true}:{}),
      ...(sheets.resources.length?{resources:sheets.resources}:{}),...(list.length?{imported:list}:{})})),siteText,[],
    (sheetURL,reason)=>console.warn('foafnaut: imported style sheet not read:',sheetURL,reason));
  for(const r of imported)sources.push({kind:'Style sheet',url:r.url,source:r.source});
  // Background images (CSS url() in background declarations, WebDocument.backgroundImageRequests):
  // listed by the first inspect for style elements and attributes, by the inspect with the sheets
  // for the sheets; read as the page's images are. An engine that lists none gets none.
  const knownImages=new Set((facts.images??[]).map(image=>image.key));
  const backgroundWanted=[...(facts.backgroundImages??[]),...(sheetsFacts?.backgroundImages??[])]
    .filter(image=>!knownImages.has(image.key)&&(knownImages.add(image.key),true));
  if(backgroundWanted.length){
    const more=await pageImages(backgroundWanted);
    for(const key of ['images','heldImages'])if(Array.isArray(more[key]))images[key]=[...(images[key]??[]),...more[key]];
  }
  const webFonts=await pageWebFonts(page,sheets.resources);
  // The XSLT result's syntax (html for the output methods html and text) goes with the page to every
  // request (pageLayoutFields): an .xml address must not make the result parse as XML.
  const next={url:page.url,...(page.copy?{copy:page.copy}:{}),...(page.syntax?{syntax:page.syntax}:{}),title:facts.title,baseURL:facts.baseURL,source:page.source,sources,...images,liberal,...(webFonts.length?{webFonts}:{}),
    ...(sheets.resources.length?{resources:sheets.resources}:{}),...(sheets.resourceFailures.length?{resourceFailures:sheets.resourceFailures}:{}),
    ...(imported.length?{imported}:{})};
  if(Array.isArray(facts.diagnostics))addEntries(next,facts.diagnostics);
  if(facts.icon){const icon=await tabIcon(facts.icon);if(icon)next.icon=icon;}
  // The page is drawn first and its scripts start after that frame, as deferred scripts do:
  // a slow start turn (QuickJS in WasmVM) no longer keeps the page blank.
  if(facts.scripts?.some(s=>s.kind==='classic')){next.pendingScripts=facts.scripts;next.scripted=true;}
  return next;
}
// Web fonts (CSS Fonts 4 §4): Lean says which @font-face faces the page's rendered text uses
// (fontFaces), each with its URLs in order. The page fetches the first it can, from this site
// only and within the size caps, and gives the bytes to Lean, which checks the font with the
// font policy and holds it by SHA-256. A face that fails or is refused is left out: its text
// falls back to the next family. A page with no @font-face makes no call.
const maxFontBytes=8388608,maxPageFontBytes=16777216;
async function pageWebFonts(page,resources=[]){
  const webFonts=[];
  if(!/@font-face/i.test(page.source)&&!resources.some(r=>/@font-face/i.test(r.source)))return webFonts;
  let faces;
  try{faces=call(page.source,{op:'fontFaces',url:page.url,...(resources.length?{resources}:{})}).faces??[];}catch{return webFonts;}
  const loaded=new Map();let total=0;
  for(const face of faces)for(const src of face.sources){
    const known=loaded.get(src);
    if(known!==undefined){if(known)break;continue;}
    try{
      const bytes=await resourceBytes(src);if(!bytes)throw Error('not read (another site, or no answer)');
      if(bytes.length>maxFontBytes||total+bytes.length>maxPageFontBytes)throw Error('too large');
      const sha=[...new Uint8Array(await crypto.subtle.digest('SHA-256',bytes))].map(b=>b.toString(16).padStart(2,'0')).join('');
      fontLoad(bytes,'',sha,'web');
      total+=bytes.length;loaded.set(src,sha);webFonts.push({url:src,sha256:sha});break;
    }catch(error){loaded.set(src,'');console.warn('foafnaut: web font refused:',src,String(error.message??error));}
  }
  return webFonts;
}
// SVG animation (WebPaint, SMIL timing in Lean): the page clock starts at its first frame;
// `time` is the clock of the last frame, so a page whose animations ended keeps one state.
const animationOf=page=>page.animation??={epoch:performance.now(),time:0,running:false,has:false,clicks:[]};
const animationOptions=page=>page.animation&&(page.animation.has||page.animation.clicks.length)?{animationTime:page.animation.time,animationClicks:page.animation.clicks}:{};
// The tab icon (HTML §4.6.7.8): Lean picks the link and resolves its URL (inspect `icon`,
// WebDocument.iconURL) and prepares the bytes (iconPrepare); the shell draws it in the tab.
// Only this site's files are read. An engine without iconPrepare (asked once) has no icons;
// an icon that does not load or that Lean refuses is left out.
let engineIcons;
const iconProbe='<svg xmlns="http://www.w3.org/2000/svg" width="16" height="16"/>';
function hasIcons(){
  if(engineIcons===undefined){try{engineIcons=call('',{op:'iconPrepare',base64:btoa(iconProbe),scale:1}).kind==='svg';}catch{engineIcons=false;}}
  return engineIcons;
}
async function tabIcon(url){
  try{
    if(!hasIcons())return;
    const bytes=await resourceBytes(url,65536);if(!bytes||bytes.length>65536)return;
    return call('',{op:'iconPrepare',base64:toBase64(bytes),scale:Math.max(2,scale)});
  }catch(error){console.warn('foafnaut: tab icon left out:',url,String(error.message??error));}
}
// Lean lists the images a page wants (SVG image, HTML img) by key. The page fetches only
// those of this site, with size caps, and gives the bytes back with the key. One that
// fails is left out and shows its alt text. An engine that lists no images gets none,
// so an older engine never sees the field (issue 1274).
// An engine that answers imageInfo holds images (WebDocument, issue 1292): each is sent once,
// as bytes when the engine has web_document_image_call_bin, and renders name it in
// heldImages, so a frame's request does not carry the image. Others get `images`.
// A page's images: 6 MiB as Base64; an engine that holds images takes what it says it holds
// (imageInfo maxBytes, 32 MiB), never above 64 MiB (large images are held reduced there).
const maxImageBytes=4194304,maxBase64PageImageBytes=6291456;
let engineImageBytes;
function maxPageImageBytes(){
  if(engineImageBytes===undefined){
    try{const n=holdsImages()?Number(call('',{op:'imageInfo'}).maxBytes):NaN;engineImageBytes=Number.isFinite(n)&&n>0?Math.min(n,67108864):maxBase64PageImageBytes;}
    catch{engineImageBytes=maxBase64PageImageBytes;}
  }
  return engineImageBytes;
}
let engineHoldsImages;
function holdsImages(){
  if(engineHoldsImages===undefined){try{engineHoldsImages=(call('',{op:'imageInfo'}).ops??[]).includes('imageLoad');}catch{engineHoldsImages=false;}}
  return engineHoldsImages;
}
function imageLoad(bytes,key,sha){
  if(typeof module._web_document_image_call_bin!=='function'||typeof module._malloc!=='function'){
    let text='';
    for(let i=0;i<bytes.length;i+=32768)text+=String.fromCharCode(...bytes.subarray(i,i+32768));
    return call('',{op:'imageLoad',key,sha256:sha,imageBase64:btoa(text)});
  }
  const input=module._malloc(Math.max(1,bytes.length));
  if(!input)throw Error('Lean engine allocation failed');
  try{
    module.HEAPU8.set(bytes,input);
    const pointer=module.ccall('web_document_image_call_bin','number',['number','number','string','string'],[input,bytes.length,key,sha]);
    if(!pointer)throw Error('Lean engine allocation failed');
    try{const result=JSON.parse(module.UTF8ToString(pointer));if(result?.error)throw Error(result.error);return result;}
    finally{module.ccall('web_render_free',null,['number'],[pointer]);}
  }finally{module._free(input);}
}
async function pageImages(wanted){
  const fetched=await pageImageBytes(wanted);
  if(!fetched.length)return {};
  if(holdsImages()){
    const heldImages=[];
    for(const {key,bytes} of fetched){
      const sha=[...new Uint8Array(await crypto.subtle.digest('SHA-256',bytes))].map(b=>b.toString(16).padStart(2,'0')).join('');
      try{imageLoad(bytes,key,sha);heldImages.push({key,sha256:sha});}catch(error){console.warn('foafnaut: image not held:',key,String(error));}
    }
    return {heldImages};
  }
  return {images:fetched.map(({key,bytes})=>{
    let text='';
    for(let i=0;i<bytes.length;i+=32768)text+=String.fromCharCode(...bytes.subarray(i,i+32768));
    return {key,base64:btoa(text)};
  })};
}
async function pageImageBytes(wanted){
  const images=[];let total=0;
  for(const {key,url} of wanted??[]){
    try{
      const bytes=await resourceBytes(new URL(url).href,maxImageBytes);if(!bytes)continue;
      if(bytes.length>maxImageBytes||total+bytes.length>maxPageImageBytes())continue;
      total+=bytes.length;
      images.push({key,bytes});
    }catch{}
  }
  return images;
}
// Page scripts run by Lean (WebScripts.lean): QuickJS-NG compiled to WebAssembly runs in
// WasmVM inside this engine, on the page's Lean DOM, and the Lean event loop decides every
// callback. The host browser's JavaScript never runs a page script. Only when the engine
// answers scriptSession info AND the guest module (docs/web/hub/wasm-guests/, published beside
// the engine runtime by factoidal-builds) loads; otherwise the page shows without its scripts, as before. An
// older engine answers "unknown document operation" (no new export is called, issue 1274).
let engineScripts,scriptOps=[],scriptEngines=[],quickjsLoaded=false;
// The page script setting (WebRenderScript.plan): "" is Lean's default, BubblePopJS, as in the
// app (the host name Lean's default is asked for: `scriptHost`). A saved setting is kept.
// Lean says what a setting means; an engine from before the op (probed once) runs QuickJS-NG.
let scriptSetting='',planOp=true;
const scriptHost='native';
function planFor(setting,scripts,unavailable=''){
  if(planOp)try{return call('',{op:'scriptPlan',setting,scripts,host:scriptHost,...(unavailable?{unavailable}:{})});}catch{planOp=false;}
  return {engine:'quickjs',name:'QuickJS-NG',run:scripts>0&&!unavailable,marker:'',notice:unavailable};
}
// The chrome marker of the page's scripts: the engine that runs them, else what the setting says.
function scriptMarker(){
  if(!doc?.scripted||!planOp)return {};
  if(doc.scriptStopped)return {script:'JS STOPPED'};
  const marker=planFor(doc.script?.engine??doc.scriptEngine??scriptSetting,1).marker;
  return marker?{script:marker}:{};
}
// AOT (docs/designissues/2026-11-08-wasmvm-aot.md): an engine whose scriptSession info says
// aot:true translates the guest (validated by Lean) into a module for this browser's own
// WebAssembly engine, which then runs QuickJS at near native speed. Lean still decides
// everything: it asks for the instance and for each run of an export (drive), every import
// of the guest is a Lean host function (aotImports), and the DOM commands and the event
// loop stay Lean's. This code only copies bytes and calls what Lean names. Without aot in
// the info, or when the module does not compile, the guest runs in WasmVM as before.
let aot,guest;
let scriptInfo;
async function hasScripts(){
  if(engineScripts!==undefined)return engineScripts;
  engineScripts=false;
  try{scriptInfo=call('',{op:'scriptSession',action:'info'});scriptOps=scriptInfo.ops??[];if(!scriptOps.includes('start'))return false;}catch{return false;}
  scriptEngines=scriptInfo.engines??['quickjs'];
  engineScripts=true;
  // An engine with scriptSession takes the five arguments of the bytes call.
  fontBytesTakeFallback=true;
  return true;
}
// The QuickJS-NG guest: fetched and translated only when a page is to run on it, so a page on
// BubblePopJS (the default) pays nothing for it.
let guestLoading;
function loadGuest(){return guestLoading??=loadGuestOnce();}
async function loadGuestOnce(){
  const info=scriptInfo;
  try{
    const response=await fetch(new URL('../wasm-guests/qjs-wasmvm.wasm',import.meta.url));
    if(!response.ok)return;
    const bytes=new Uint8Array(await response.arrayBuffer());
    if(info.aot===true&&typeof module._web_document_call_bin==='function'){
      try{
        fontLoad(bytes,'guest:quickjs-aot','',false);
        const {head,sections}=callSections('',{op:'scriptSession',action:'aotModule'});
        aot={head,compiled:await WebAssembly.compile(sections[0])};
      }catch(error){aot=undefined;console.warn('foafnaut: page scripts in WasmVM, not AOT:',String(error.message??error));}
    }
    if(!aot)fontLoad(bytes,'guest:quickjs','',false);
    scriptStats.path=aot?'aot':'wasmvm';
    quickjsLoaded=true;
  }catch(error){console.warn('foafnaut: the QuickJS-NG guest did not load:',String(error.message??error));}
}
function startPendingScripts(page){
  if(!page?.pendingScripts)return;
  // The start turn (and the QuickJS guest, when a page runs on it) come after the page's frame:
  // the draw loop calls this just after posting it (a turn would block the worker). The timer
  // is for a frame that never comes (a page that is refused, an engine error).
  const start=async()=>{
    clearTimeout(timer);page.afterFrame=undefined;
    if(doc!==page||!page.pendingScripts)return;
    const scripts=page.pendingScripts;page.pendingScripts=undefined;
    try{if(await hasScripts()&&doc===page)await startScripts(page,scripts);}
    catch(error){scriptFailed(page,error,'start');}
  };
  const timer=setTimeout(start,400);
  page.afterFrame=start;
}
// A request answered as bytes: the JSON head and its raw sections (WebDocument.packAnswer).
function callSections(source,options){
  const pointer=module.ccall('web_document_call_bin','number',['string','string','number','number','number'],[source,JSON.stringify(options),1,1,0]);
  if(!pointer)throw Error('Lean engine allocation failed');
  let buffer;
  try{const heap=module.HEAPU8;buffer=heap.slice(pointer,pointer+new DataView(heap.buffer,pointer,4).getUint32(0,true)).buffer;}
  finally{module.ccall('web_render_free',null,['number'],[pointer]);}
  const view=new DataView(buffer),headSize=view.getUint32(4,true),count=view.getUint32(8,true);
  let offset=12+4*count;
  const head=JSON.parse(textDecoder.decode(new Uint8Array(buffer,offset,headSize)));
  if(head?.error)throw Error(head.error);
  offset+=headSize;
  const sections=[];
  for(let i=0;i<count;i++){const length=view.getUint32(12+4*i,true);sections.push(new Uint8Array(buffer,offset,length));offset+=(length+3)&~3;}
  return {head,sections};
}
const toBase64=bytes=>{let text='';for(let i=0;i<bytes.length;i+=32768)text+=String.fromCharCode(...bytes.subarray(i,i+32768));return btoa(text);};
function writeGuest(writes){
  if(!writes?.length)return;
  const memory=new Uint8Array(guest.exports[aot.head.memory].buffer);
  for(const [at,data] of writes){const text=atob(data);for(let i=0;i<text.length;i++)memory[at+i]=text.charCodeAt(i);}
}
// The guest's imports: import k calls Lean's host function for binding k with the bytes of
// the ranges Lean's table says it reads, and copies back what Lean wrote.
function aotImports(session){
  const imports={};
  aot.head.imports.forEach((imp,k)=>{
    imports[imp.name]=(...args)=>{
      const memory=new Uint8Array(guest.exports[aot.head.memory].buffer),reads=[];
      for(const [p,l,bound] of imp.reads){const at=args[p]>>>0,length=args[l]>>>0;if(length<=bound&&at+length<=memory.length)reads.push([at,toBase64(memory.subarray(at,at+length))]);}
      scriptStats.hostCalls++;
      const answer=call('',{op:'scriptSession',action:'host',session,id:k,args:args.map(a=>typeof a==='bigint'?String(a):a),
        memSize:memory.length,reads,fuel:String(guest.exports[aot.head.fuel].value)},1,1,false);
      if(answer.trap!==undefined)throw new WebAssembly.RuntimeError(answer.trap);
      if(answer.exit!==undefined)throw Object.assign(Error('exit'),{aotExit:answer.exit});
      writeGuest(answer.writes);
      return imp.results[0]==='i64'?BigInt(answer.results[0]):answer.results[0];
    };
  });
  return imports;
}
// Do what Lean asks until the turn's answer comes: a fresh instance, a run of an export with
// the fuel Lean gives, or bytes of the guest's memory.
function drive(answer){
  try{
    while(answer?.aot){
      writeGuest(answer.writes);
      const ask=answer.aot;let reply;
      if(ask.do==='instantiate'){
        try{guest=new WebAssembly.Instance(aot.compiled,{[aot.head.importModule]:aotImports(answer.session)});reply={memSize:guest.exports[aot.head.memory].buffer.byteLength};}
        catch(error){reply={error:String(error.message??error)};}
      }else if(ask.do==='invoke'){
        const fuel=guest.exports[aot.head.fuel];fuel.value=BigInt(ask.fuel);
        try{const r=guest.exports[ask.export](...ask.args);reply={values:r===undefined?[]:[r>>>0]};}
        catch(error){reply=error?.aotExit!==undefined?{exit:error.aotExit}:{trap:String(error.message??error)};}
        reply.fuel=String(fuel.value);reply.memSize=guest.exports[aot.head.memory].buffer.byteLength;
      }else if(ask.do==='read'){
        const memory=new Uint8Array(guest.exports[aot.head.memory].buffer);
        reply=ask.ptr+ask.len<=memory.length?{bytes:toBase64(memory.subarray(ask.ptr,ask.ptr+ask.len))}:{error:'out of bounds memory access'};
      }else reply={error:'unknown ask'};
      answer=call('',{op:'scriptSession',action:'resume',session:answer.session,reply},1,1,false);
    }
    if(aot)writeGuest(answer?.writes);
  }catch(error){try{call('',{op:'scriptSession',action:'close'});}catch{}throw error;}
  return answer;
}
// One scriptSession action: the call, then what it asks of the guest (AOT); timed for the stats.
// A trap in the script engine (the browser's WebAssembly stack ran out, or a Wasm trap): the
// page already drawn stays, its scripts stop, and its console says why. A saved stack pointer
// is put back so the engine's own stack does not stay down after the trap (an engine built
// before stackRestore: after two traps scripts stay off until the page is reloaded). Scripts
// never move to the other engine.
const runtimeFunction=name=>{const d=Object.getOwnPropertyDescriptor(module,name);return typeof d?.value==='function'?d.value:undefined;};
let scriptStackTop,scriptTraps=0;
function scriptFailed(page,error,what){
  const message=String(error?.message??error);
  // An answer that says the session is gone (page-load.mjs scriptFailure): the page's scripts end here.
  if(scriptSessionGone(message)){
    if(!page?.script)return;
    console.warn(`foafnaut: page scripts stopped (${what}): the engine no longer holds this page's script session (${message})`);
    page.script=undefined;page.pendingScripts=undefined;page.scriptStopped=true;
    if(page===doc)request();
    return;
  }
  if(!(error instanceof WebAssembly.RuntimeError||error instanceof RangeError)){console.warn(`foafnaut: page script ${what}:`,message);return;}
  const restore=runtimeFunction('stackRestore');
  if(restore&&scriptStackTop!==undefined)restore(scriptStackTop);
  scriptTraps++;
  console.error(`foafnaut: page scripts stopped (${what}):`,message);
  if(!page)return;
  page.script=undefined;page.pendingScripts=undefined;page.scriptStopped=true;
  addEntries(page,[{source:'System',severity:'error',feature:'script',where:page.url,
    message:`Page scripts stopped: the script engine failed (${message}). The page stays as it was drawn.`,action:'scripts stopped'}]);
  if(page===doc)request();
}
function scriptCall(source,request){
  if(!runtimeFunction('stackRestore')&&scriptTraps>=2)throw Error('page scripts are off after two engine failures; reload the page');
  scriptStackTop??=runtimeFunction('stackSave')?.();
  const t0=performance.now();let answer;
  try{answer=syncAnswers(drive(call(source,request)));}catch(error){scriptStats.error=String(error.message??error);throw error;}
  scriptStats.turns++;scriptStats.lastMs=Math.round((performance.now()-t0)*100)/100;scriptStats.ms+=scriptStats.lastMs;
  scriptStats.instructions=answer?.instructions;
  return answer;
}
// Page requests (XMLHttpRequest, fetch). The engine decides each one (L4Factoidal/Net/PageFetch.lean:
// what a page may reach, the scheme rules, a final URL outside the policy is withheld); this host
// only moves bytes. Here the browser that runs the Hub makes the request for the Hub's own origin
// and enforces its own CORS (`hostCors`): it follows redirects and preflights itself. Never a
// cookie or other credential (credentials "omit"), no cache, no referrer; a body of at most
// 64 MiB. DNS is that browser's (no pinned address on the Hub).
const NET_MAX=67108864;
const b64=bytes=>{let s='';for(let i=0;i<bytes.length;i+=32768)s+=String.fromCharCode(...bytes.subarray(i,i+32768));return btoa(s);};
const wireBody=w=>w.bodyBase64!==undefined?Uint8Array.from(atob(w.bodyBase64),c=>c.charCodeAt(0)):undefined;
async function netAnswer(w){
  if(w.resolve)return {id:w.id,addresses:[]};
  // a WebSocket connection's wires (Net.WebSocket): this host has no sockets yet, so the
  // connection fails (status 0) and nothing goes out
  if(String(w.method).startsWith('WEBSOCKET'))return {id:w.id,status:0};
  try{
    const r=await fetch(w.url,{method:w.method,headers:w.headers,body:wireBody(w),credentials:'omit',redirect:'follow',mode:'cors',
      cache:'no-store',referrerPolicy:'no-referrer',signal:AbortSignal.timeout(300000)});
    const bytes=new Uint8Array(await r.arrayBuffer());
    if(bytes.length>NET_MAX)return {id:w.id,status:0};
    return {id:w.id,status:r.status,statusText:r.statusText,headers:[...r.headers],bodyBase64:b64(bytes),url:r.url};
  }catch{return {id:w.id,status:0};}
}
// A sync request of a turn (netSync): the engine undid the run; it runs again with the answer.
// A worker may make a sync request, so the call stays synchronous, as the engine's calls are.
function netAnswerSync(w){
  if(w.resolve)return {id:w.id,addresses:[]};
  if(String(w.method).startsWith('WEBSOCKET'))return {id:w.id,status:0};
  try{
    const x=new XMLHttpRequest();
    x.open(w.method,w.url,false);x.withCredentials=false;x.responseType='arraybuffer';
    for(const [n,v] of w.headers)try{x.setRequestHeader(n,v);}catch{/* a name the browser forbids */}
    x.send(wireBody(w)??null);
    const bytes=new Uint8Array(x.response??new ArrayBuffer(0));
    if(bytes.length>NET_MAX)return {id:w.id,status:0};
    const headers=x.getAllResponseHeaders().trim().split(/\r\n/).filter(Boolean).map(l=>{const i=l.indexOf(':');return [l.slice(0,i).trim(),l.slice(i+1).trim()];});
    return {id:w.id,status:x.status,statusText:x.statusText,headers,bodyBase64:b64(bytes),url:x.responseURL};
  }catch{return {id:w.id,status:0};}
}
function syncAnswers(turn){
  for(let i=0;turn?.netSync&&i<4096;i++)
    turn=drive(call('',{op:'scriptSession',action:'syncAnswer',session:turn.session,answer:netAnswerSync(turn.netSync)}));
  return turn;
}
function netRequests(page,turn){
  for(const w of turn.netRequests??[])netAnswer(w).then(answer=>{
    if(page.script?.session!==turn.session)return;
    try{scriptTurn(page,scriptCall('',{op:'scriptSession',action:'net',session:turn.session,results:[answer]}));}
    catch(error){scriptFailed(page,error,'page request');}
  });
}
// Page script timings for ?stats=1 and the measurements (window.foafnautFrame.scripts).
const scriptStats={path:'none',turns:0,ms:0,lastMs:0,hostCalls:0,instructions:0};
async function startScripts(page,scripts){
  const resources=[];
  for(const s of scripts)if(s.kind==='classic'&&s.src){
    try{const r=await fetchText(s.url);resources.push({nodeId:s.nodeId,source:r.source});page.sources.push({kind:'Script',url:r.url,source:r.source});}
    catch(error){console.warn('foafnaut: script not fetched:',s.url,String(error.message??error));
      addEntries(page,[{source:'System',severity:'error',feature:'script',where:s.url,message:`script not read: ${String(error.message??error)}`,action:'script not run'}]);}
  }
  // The viewport and the render request that lays the page out for its scripts' layout
  // reads (clientWidth, getBoundingClientRect); an engine without them ignores the fields.
  // The layout fields of the page's renders (pageLayoutFields), so that the layout its scripts
  // read is the one the page is drawn with: the same sheets, images and fonts.
  const layout={...pageLayoutFields({...page,commands:undefined}),textScalePercent:percent,zoomUnit:zoomUnit()};
  // The setting: Lean's plan says which engine runs the page, or why none does.
  let plan=planFor(scriptSetting,1);
  if(plan.run&&plan.engine==='quickjs')await loadGuest();
  if(plan.run&&!scriptEngines.includes(plan.engine))plan=planFor(scriptSetting,1,`this engine has no ${plan.name}`);
  else if(plan.run&&plan.engine==='quickjs'&&!quickjsLoaded)plan=planFor(scriptSetting,1,'the QuickJS-NG guest module did not load');
  page.scriptEngine=plan.engine;
  if(!plan.run){if(plan.notice)console.warn('foafnaut:',plan.notice);if(page===doc)request();return;}
  // The first page of a session starts before the history exists: no shell then.
  const turn=scriptCall(page.source,{op:'scriptSession',action:'start',url:page.url,resources,width,height,zoomUnit:zoomUnit(),...(history?{shell:shell()}:{}),layout,
    ...(plan.engine==='bubblepop'?{engine:'bubblepop'}:{}),...(page.encoding?{encoding:page.encoding}:{}),...(page.syntax?{syntax:page.syntax}:{}),
    ...(scriptOps.includes('net')?{network:true,hostCors:true}:{}),
    // the start in slices (page-load.mjs startSliceSteps): the page is drawn after its classic
    // scripts and the first slice of the rest; the timer turns go on with the start
    sliceSteps:startSliceSteps,
    // the layer surface replays page GPU commands on WebGPU (not in CPU mode)
    ...(!cpuMode&&self.navigator?.gpu?{gpuReplay:true}:{})});
  scriptStats.startMs=scriptStats.lastMs;scriptStats.engine=plan.engine;
  page.script={session:turn.session,turn,epoch:performance.now()-turn.clock,engine:plan.engine};
  scriptTurn(page,turn,true);
}
// A turn's logs, and a new frame only when the DOM changed: no DOM change, no layout (the
// commands are part of the render request and so of the layout key).
function scriptTurn(page,turn,first=false){
  for(const line of turn.logs)console.log('page:',line.replace(/^\u0001(\w+)\u0001/,'$1: '));
  for(const line of turn.errors)console.warn('page error:',line);
  addEntries(page,[...turn.logs.map(message=>({source:'page',severity:'log',message})),...turn.errors.map(message=>({source:'page',severity:'error',message}))]);
  if(page.script)page.script.turn=turn;
  // A navigation of the page itself that Lean planned (a form submitted, HTML §4.10.21.3): a GET
  // in this tab loads its URL, as the window does. POST and a new tab are the window's for now:
  // said in the console (a page request here can carry no body yet).
  if(turn.navigate&&page===doc){
    if(turn.navigate.method==='get'&&!turn.navigate.target)navigate(turn.navigate.url);
    else addEntries(page,[{source:'System',severity:'warning',feature:'form submission',where:turn.navigate.url,
      message:`${turn.navigate.method.toUpperCase()}${turn.navigate.target?' to a new tab':''} is not made on the Hub yet`,action:'not sent'}]);
  }
  netRequests(page,turn);
  // The start turn comes before the page is shown: its commands make the objects.
  if(turn.gpu?.length)gpuTake(turn.gpuPage,turn.gpu);
  // The turn's commands and animated values (page-load.mjs takeTurn, the rule of every host): a
  // new frame when either changed, on the layered path as the window draws it, so that Lean
  // decides the cost (a kept layout and its damage rectangles for a transform or an opacity). A
  // frame of the whole page without layers costs a full redraw and a new render plan each time:
  // at the rate of the Spinal Tap page's requestAnimationFrame turns its frames took 0.4 to 3.3 s
  // (issue 450).
  // Scripts first (page-load.mjs scriptsFirst): while the page's start has not finished, a change
  // waits for the start to end or for a few times the last layout's time (scriptTimers draws it).
  if(takeTurn(page,turn)&&page===doc){
    bandWanted=layered!==false&&!!L;
    // (the start turn's own change is in the page's first frame: only later turns wait)
    if(!first&&scriptsFirst({now:performance.now(),more:turn.startMore===true,changedAt:changeHeld,layoutMs:lastLayoutMs}))changeHeld??=performance.now();
    else{changeHeld=undefined;request();}
  }
  if(turn.fetches?.length&&page.script)workerFetches(page,turn.fetches);
}
// A change of the page that waits for its start (scriptsFirst), since when; and the last layout's time.
let changeHeld,lastLayoutMs=0;
// Dedicated workers (BubblePopJS; docs/designissues/2026-11-09-dedicated-workers.md): the
// scripts a page's workers wait for, read as the page's own scripts are (Lean checked the
// worker's URL is of the page's origin), then the turn goes on.
async function workerFetches(page,fetches){
  const session=page.script.session;
  // The status, the type and X-Content-Type-Options go to Lean as the server sent them: Lean
  // decides whether the answer is a script (nosniff, LeanJSWorkers.scriptAccepted).
  const results=await Promise.all(fetches.map(f=>fetchedAnswer(f,rawOverFetch(fetch))));
  if(page.script?.session!==session)return;
  try{scriptTurn(page,scriptCall('',{op:'scriptSession',action:'fetched',session,results}));}
  catch(error){console.warn('foafnaut: worker scripts:',String(error.message??error));}
}
// Page GPU commands (docs/designissues/2026-11-08-page-gpu.md): Lean validated each one
// (L4Factoidal.PageGpu) and gives them in the turn; the layer surface replays them and draws
// the page canvases into the page layer. The log is what a new device needs to make the
// page's objects again: every command but passes, and only the last write of each range.
let gpuPage=-1,gpuLog=[],gpuPending=[],gpuFed,gpuBusy=false,gpuAgain=false;
function gpuTake(p,commands){
  if(p!==gpuPage){gpuPage=p;gpuLog=[];gpuPending=[];}
  for(const c of commands){
    if(c.k==='write'){const i=gpuLog.findIndex(x=>x.k==='write'&&x.g[1]===c.g[1]&&x.offset===c.offset&&x.data.length===c.data.length);if(i>=0)gpuLog.splice(i,1);}
    // A 2D canvas's pixels are the whole canvas: only the last of each canvas is needed.
    if(c.k==='pixels'){const i=gpuLog.findIndex(x=>x.k==='pixels'&&x.g[1]===c.g[1]);if(i>=0)gpuLog.splice(i,1);}
    // Passes, compute passes, copies and readbacks happen once: a new device does not repeat them.
    if(c.k!=='pass'&&c.k!=='cpass'&&c.k!=='copy'&&c.k!=='read')gpuLog.push(c);
  }
  gpuPending.push(...commands);
  gpuShow();
}
/** Give the layer surface what it has not had: the whole log for a new surface or page. */
async function gpuFeed(){
  if(!layerSurface||gpuPage<0)return;
  const p=gpuPage;let reads;
  if(gpuFed!==layerSurface||layerSurface.pageGpuStats?.page!==gpuPage){
    gpuFed=layerSurface;const log=gpuLog;gpuPending=[];reads=await layerSurface.replayGpu(gpuPage,log);
  }else if(gpuPending.length){const now=gpuPending;gpuPending=[];reads=await layerSurface.replayGpu(gpuPage,now);}
  // GPU readbacks (mapAsync) go back to Lean, which resolves the page's promise in a task.
  if(reads?.length&&doc?.script?.session===p){
    try{scriptTurn(doc,scriptCall('',{op:'scriptSession',action:'gpuRead',session:p,results:reads}));}
    catch(error){console.warn('foafnaut: page GPU readback:',String(error.message??error));}
  }
}
/** A new page canvas frame on screen: replay, blit into the page layer, composite. No Lean call. */
async function gpuShow(){
  if(gpuBusy){gpuAgain=true;return;}
  // Page canvases are drawn into the page layer: with no band on screen, ask Lean for one.
  if(!doc||doc.script?.session!==gpuPage)return;
  if(!drawing&&layered!==false&&L&&(!current||current.doc!==doc)){bandWanted=true;request();return;}
  if(drawing||!layerSurface||!current||current.doc!==doc)return;
  gpuBusy=true;
  try{
    do{
      gpuAgain=false;
      const start=performance.now();
      await gpuFeed();
      if(drawing||!current||current.doc!==doc||!layerSurface.refreshCanvases())continue;
      const {offset}=L.clampOffset(current.answer.layers,scroll);
      const pixels=await layerSurface.composite(width,height,offset);
      shownOffset=offset;
      const done=performance.now(),rgba=surfaceCanvas?undefined:pixels;
      axFrame();post({type:'frame',width,height,title:doc.title,rgba:rgba?.buffer,presented:!rgba,
        stats:{path:surfaceCanvas?'page-gpu':'page-gpu-readback',layoutMs:0,drawMs:Math.round(done-start),totalMs:Math.round(done-start),
          primitives:0,url:doc.url,address:field.address,scroll,tabs:tabs.length,theme,percent,leanRenders:0,leanCalls,chromeRenders,
          pageGpu:layerSurface.pageGpuStats,scripts:{...scriptStats},bandTop:current.answer.layers.bandTop,offset}},rgba?[rgba.buffer]:[]);
    }while(gpuAgain);
  }catch(error){console.warn('foafnaut: page GPU frame:',String(error.message??error));}
  finally{gpuBusy=false;}
}
// Timers and animation frames: the page's virtual clock follows real time since its scripts started.
// Lean runs at most one animation frame a turn. Frame pacing: no turn while a frame is pending
// (asked for or being drawn), so each presented frame has at most one turn before it.
// The next check is at the page's next wake (at most 16 ms away): a fixed 16 ms interval beat
// against 16 ms animation frames and missed some of them.
function scriptTimers(){
  const script=doc?.script;
  // a change that waited for the page's start is drawn when the start ended or waited long enough
  if(changeHeld!==undefined&&(!script||!scriptsFirst({now:performance.now(),more:script.turn.startMore===true,changedAt:changeHeld,layoutMs:lastLayoutMs}))){changeHeld=undefined;request();}
  if(!script||drawing||dirty||script.turn.nextWake===null||script.turn.nextWake===undefined)return 16;
  // While its start is not finished the page's clock moves only by its own steps, as in a start
  // made in one turn: the time a draw took between two slices is not time its timers saw pass.
  if(script.turn.startMore===true)script.epoch=performance.now()-script.turn.clock;
  let elapsed=performance.now()-script.epoch;
  if(elapsed<script.turn.nextWake)return script.turn.nextWake-elapsed;
  // A page whose callbacks take longer than real time would fall further behind at each
  // advance (each one running every frame it missed): the virtual clock moves at most
  // 100 ms past the page's next wake per advance, and the epoch slips by the rest. A page that
  // only waited for its timer is not behind. Measured from the page's own clock (as before),
  // the Spinal Tap page's 600 ms timer took about 1.5 s of real time, its clock stepping
  // 100 ms an advance towards the timer (issue 450).
  const due=Math.max(script.turn.clock,script.turn.nextWake);
  if(elapsed-due>100){script.epoch+=elapsed-due-100;elapsed=due+100;}
  // A slice of at most turnSliceSteps steps (page-load.mjs): the rest is due at once, after the
  // input messages that came meanwhile.
  try{scriptTurn(doc,scriptCall('',{op:'scriptSession',action:'advance',session:script.session,ms:Math.max(0,Math.ceil(elapsed-script.turn.clock)),sliceSteps:turnSliceSteps}));}
  catch(error){scriptFailed(doc,error,'timers');script.turn.nextWake=null;}
  const next=script.turn.nextWake;
  return next===null||next===undefined?16:next-(performance.now()-script.epoch);
}
let scriptWait=16;
const scriptTick=()=>setTimeout(()=>{let wait=16;try{wait=scriptTimers();}finally{scriptWait=Math.max(1,Math.min(16,Math.ceil(wait)));scriptTick();}},scriptWait);
scriptTick();
function scriptClick(x,y){
  const script=doc?.script;if(!script)return;
  try{
    const node=call(doc.source,{op:'nodeAt',...pageLayoutFields(doc),textScalePercent:percent,zoomUnit:zoomUnit(),shell:shell(),x,y},width,height).node;
    if(typeof node==='number')scriptTurn(doc,scriptCall('',{op:'scriptSession',action:'click',session:script.session,node}));
  }catch(error){scriptFailed(doc,error,'click');}
}
// Pointer input for page scripts: Lean finds the target and its coordinates (nodeAt), then
// dispatches pointer and mouse events, a click on release, at most one move in a frame
// (WebScripts pointer). An engine without the action gets a click on release, as before.
const scriptPointers=()=>scriptOps.includes('pointer');
function scriptPointer(kind,x,y,pointerType){
  const script=doc?.script;if(!script)return;
  try{
    const at=call(doc.source,{op:'nodeAt',...pageLayoutFields(doc),textScalePercent:percent,zoomUnit:zoomUnit(),shell:shell(),x,y},width,height);
    if(typeof at.node!=='number')return;
    const down=kind==='down'||kind==='move';
    scriptTurn(doc,scriptCall('',{op:'scriptSession',action:'pointer',session:script.session,kind,...at,button:0,buttons:down?1:0,
      pressure:down?0.5:0,pointerType:pointerType??'mouse'}));
  }catch(error){scriptFailed(doc,error,'pointer');}
}
// A key for the page (issue 1139; WebScripts action key, WebDriver.HostKeys): the page sees
// keydown first; the key's command from Lean's table (scrolling) runs as its default action only
// when the page did not cancel it (the turn's keyDefault). A page with no scripts takes the
// command at once. With an engine that takes key phases (issue 1074) a held key is held until its
// keyup; an older engine gets a whole press at keydown and nothing at keyup.
function pageKey(data){
  const run=()=>{if(data.phase!=='up'&&data.command!==undefined)command(data.command);};
  const script=doc?.script;
  if(!script||!scriptOps.includes('key')){run();return;}
  const phases=scriptInfo?.keyPhases===true;
  if(data.phase==='up'&&!phases)return;
  try{
    const turn=scriptCall('',{op:'scriptSession',action:'key',session:script.session,key:data.key,modifiers:data.modifiers??0,...(phases?{phase:data.phase}:{})});
    scriptTurn(doc,turn);
    if(turn.keyDefault!==false)run();
  }catch(error){scriptFailed(doc,error,'key');run();}
}
function scriptResize(){
  const script=doc?.script;if(!script||!scriptOps.includes('resize'))return;
  try{scriptTurn(doc,scriptCall('',{op:'scriptSession',action:'resize',session:script.session,width,height,zoomUnit:zoomUnit(),shell:shell()}));}
  catch(error){scriptFailed(doc,error,'resize');}
}
// foafnaut://wasm (issue 1244): WebAssembly run by WasmVM, the engine written in Lean, inside this
// Lean engine. The host browser's WebAssembly never runs the module: the page only fetches its
// bytes (same origin, .wasm only) and Lean decodes, checks and runs them. Lean draws the page.
// An engine from before these ops answers wasmInfo with "unknown document operation" (no new
// export is called, issue 1274), and the page then says that it needs a newer engine.
const wasmURL='foafnaut://wasm',maxWasmBytes=1048576;
let engineWasm;
function hasWasm(){
  if(engineWasm===undefined){try{engineWasm=call('',{op:'wasmInfo'}).engine==='WasmVM';}catch{engineWasm=false;}}
  return engineWasm;
}
const wasmNeedsEngine=url=>({url,title:'Needs a newer engine',sources:[],source:'<!doctype html><html lang="en"><head><meta charset="utf-8"><title>Needs a newer engine</title>'+
  '<style>body{font-family:sans-serif;margin:16px;font-size:14px;line-height:20px;color:#203040;background:#f4f4ee}h1{margin:0 0 8px 0;font-size:22px;line-height:28px;color:#a0186a}p{margin:0 0 8px 0}</style></head><body>'+
  '<h1>WebAssembly in Lean needs a newer engine</h1><p>This page runs WebAssembly modules with WasmVM, the WebAssembly engine written in Lean, inside the Foafnaut engine.</p>'+
  '<p>The engine this page loaded is older and does not have it. The next engine release carries it.</p></body></html>'});
async function wasmModule(argument){
  const [path,exportName]=argument.split('#');
  const url=new URL(path,pagesBase);
  if(url.origin!==siteOrigin||!url.pathname.endsWith('.wasm'))throw Error('Only .wasm files of this site are run');
  const response=await fetch(url);if(!response.ok)throw Error(`HTTP ${response.status}`);
  const bytes=new Uint8Array(await response.arrayBuffer());
  if(bytes.length>maxWasmBytes)throw Error(`The module has ${bytes.length} bytes; the page takes at most ${maxWasmBytes}`);
  let text='';
  for(let i=0;i<bytes.length;i+=32768)text+=String.fromCharCode(...bytes.subarray(i,i+32768));
  return {url:url.href,wasmBase64:btoa(text),...(exportName?{export:exportName}:{})};
}
async function wasmPage(url){
  if(!hasWasm())return wasmNeedsEngine(url);
  const argument=url.slice(wasmURL.length+1);
  const answer=call('',{op:'wasmPage',...(argument?await wasmModule(argument):{})});
  return {url,title:answer.title,source:answer.source,sources:[{kind:'Generated page',url,source:answer.source}]};
}
// foafnaut://search/WORDS (WebShell.searchPage): words typed in the address bar with no search
// engine chosen. Lean writes it from the open tabs and the stored bookmarks and history (the
// page's own IndexedDB or memory store); nothing is fetched to show it.
const searchURL='foafnaut://search';
async function searchPage(url){
  const resources=browserState?await browserState.resources().catch(()=>undefined):undefined;
  const open=tabs.map((tab,i)=>i===active?doc:tab.doc).filter(Boolean).map(page=>({url:page.url,title:page.title??''}));
  let answer;
  try{answer=call('',{op:'searchPage',argument:url.slice(searchURL.length+1),tabs:open,resources:resources??[],state:resources!==undefined,search:searchSetting});}
  catch{answer={title:'Needs a newer engine',source:'<!doctype html><html lang="en"><head><meta charset="utf-8"><title>Needs a newer engine</title></head><body><h1>The search page needs a newer engine</h1><p>The words were sent to no one.</p></body></html>'};}
  return {url,title:answer.title,source:answer.source,sources:[{kind:'Generated page',url,source:answer.source}]};
}
async function statePage(url){
  if(!browserState)throw Error(`Browser state is off: ${stateReason}`);
  const answer=await browserState.page(url.slice(9));
  return {url,title:answer.title,source:answer.source,sources:[{kind:'Generated page',url,source:answer.source}]};
}
// foafnaut://sparql (owner, 2026-11-08): the SPARQL planner drawn as live debug. Lean parses,
// plans and runs the query and writes the page; the address after `foafnaut://sparql/` is
// `q=QUERY&step=N`. An engine from before these ops answers sparqlInfo with "unknown document
// operation" (no new export is called, issue 1274), and the page then says that it needs a
// newer engine.
const sparqlURL='foafnaut://sparql';
let engineSparql;
function hasSparql(){
  if(engineSparql===undefined){try{engineSparql=Array.isArray(call('',{op:'sparqlInfo'}).ops);}catch{engineSparql=false;}}
  return engineSparql;
}
const sparqlNeedsEngine=url=>({url,title:'Needs a newer engine',sources:[],source:'<!doctype html><html lang="en"><head><meta charset="utf-8"><title>Needs a newer engine</title>'+
  '<style>body{font-family:sans-serif;margin:16px;font-size:14px;line-height:20px;color:#203040;background:#f4f4ee}h1{margin:0 0 8px 0;font-size:22px;line-height:28px;color:#184078}p{margin:0 0 8px 0}</style></head><body>'+
  '<h1>The SPARQL planner page needs a newer engine</h1><p>This page draws how Factoidal plans and runs a SPARQL query, from the Lean engine.</p>'+
  '<p>The engine this page loaded is older and does not have it. The next engine release carries it.</p></body></html>'});
function sparqlPage(url){
  if(!hasSparql())return sparqlNeedsEngine(url);
  const answer=call('',{op:'sparqlPage',argument:url.slice(sparqlURL.length+1)});
  return {url,title:answer.title,source:answer.source,next:answer.next,sources:[{kind:'Generated page',url,source:answer.source}]};
}
const isSparql=url=>url===sparqlURL||url.startsWith(sparqlURL+'/');
function show(next,remember=true){
  if(remember&&doc&&!next.title?.startsWith('Page refused'))browserState?.visit(next.url,next.title??'',doc.url).catch(()=>{});
  doc=next;if(!focused)field=showURL(next.url);scroll=0;loading=false;folded=0;
  if(remember){history=push(history.history,next.url);pages++;}
  post({type:'location',url:next.url,home:next.url===homeURL,push:remember,copy:next.copy});
  request();
  startPendingScripts(next);
}
// An address from the host browser's history or from the Hub address (#…): Lean's link rules
// route it as a typed address. One that leaves this site is refused, not opened: only the
// person's own tap may open a host tab.
function visit(address){
  // The address is absolute (the page made it from a URL), so the link rules route it, with
  // their fallback on an engine from before the route op.
  const route=router.route({...site,href:address,base:homeURL});
  if(!route)return;
  if(route.route==='system'||route.route==='outside')outsideGo(route.url,false);
  else if(route.route==='command')shellCommand(route.name,route.argument);
  else if(route.route==='refuse')show(refusal(route.url,route.reason),false);
  else navigate(route.url,false);
}
// foafnaut://console: the console of a tab, as Lean writes it (op consolePage). `/N` is tab N; with
// no number, the page shown when it was asked for, or the page that a console tab shows.
let consoleFrom;
function consolePage(url){
  const pageOf=i=>i===active?doc:tabs[i]?.doc;
  const n=Number(url.slice(consoleURL.length+1));
  let source=Number.isInteger(n)&&n>0&&pageOf(n-1)?pageOf(n-1):consoleFrom??doc;consoleFrom=undefined;
  source=source?.consoleSource??source;
  const index=Math.max(0,tabs.findIndex((_,i)=>pageOf(i)===source||pageOf(i)?.consoleSource===source));
  let answer;
  try{answer=call('',{op:'consolePage',tab:index+1,title:source?.title??'',url:source?.url??'',entries:source?.console??[],
    tabs:tabs.map((_,i)=>({url:pageOf(i)?.url??'',title:pageOf(i)?.title??''}))});}
  catch{return {...sparqlNeedsEngine(url),source:'<!doctype html><html lang="en"><head><meta charset="utf-8"><title>Needs a newer engine</title></head><body><h1>The console needs a newer engine</h1><p>The engine this page loaded does not have the console op.</p></body></html>'};}
  return {url,title:answer.title,source:answer.source,sources:[{kind:'Generated page',url,source:answer.source}],consoleSource:source};
}
// foafnaut://accessibility: the accessibility tree of the page shown, as a page the engine writes
// (HTML/AccessibleTree.lean viewPage), for a person who checks what a screen reader gets.
const accessibilityURL='foafnaut://accessibility';
function accessibilityPage(url){
  const answer=call(doc.source,{...renderOptions(scroll),op:'accessibilityTree',view:true,url:doc.url},width,height);
  return {url,title:'Accessibility tree',source:answer.source,sources:[{kind:'Generated page',url,source:answer.source}]};
}
function openConsole(){const source=doc;newTab();setFocus(false);consoleFrom=source;navigate(consoleURL);}
const pageFor=url=>url===accessibilityURL?accessibilityPage(url):url===consoleURL||url.startsWith(consoleURL+'/')?consolePage(url):url.startsWith(searchURL+'/')?searchPage(url):url===graphURL?graphPage():statePages.includes(url)?statePage(url):url===wasmURL||url.startsWith(wasmURL+'/')?wasmPage(url):isSparql(url)?sparqlPage(url):prepare(url);
// The Hub's own browser pages as link targets (the start page offers "open in Foafnaut on the
// Hub" and "in Textnaut on the Hub" for a reader in an ordinary browser): in this tab, a link to
// this Foafnaut page with an address after # opens that address here, not a second Foafnaut in
// the page; a link to the Hub's Textnaut page opens in a host tab. Only these two pages.
const hubSelf=new URL('./',import.meta.url).href,hubTextnaut=new URL('../textnaut/',import.meta.url).href;
function hubPage(url){
  let u;try{u=new URL(url);}catch{return false;}
  const page=u.origin+u.pathname.replace(/index\.html$/,'');
  if(page===hubSelf&&u.hash.length>1){
    const text=u.hash.slice(1).replace(/%23/gi,'#').replace(/%25(?=2[35])/gi,'%');
    visit(/^(foafnaut:|https?:\/\/)/.test(text)?text:'https://'+text);return true;
  }
  if(page===hubTextnaut){if(doc?.outside===url)post({type:'open',url});else show(outsidePage(url));return true;}
  return false;
}
async function navigate(url,remember=true){
  if(hubPage(url))return;
  const mine=++serial;loading=true;request();
  const stamp=currentStamp;
  let next;try{next=await pageFor(url);}catch(error){next=error?.outside?outsidePage(url):refusal(url,String(error.message??error));}
  if(mine===serial){const before=currentStamp;currentStamp=stamp;try{show(next,remember);}finally{currentStamp=before;}
    if(next.start){const frame=next.start;delete next.start;graphFrame(next,frame);}}
}
// An edit in the address bar. Lean gives the new state and the text for the clipboard,
// which the page writes (issue 1268).
function edit(action,text=''){
  const {clipboard,...next}=call('',{op:'shellEdit',shell:shell(),action,text});
  field=next;request();
  if(clipboard)post({type:'clipboard',text:clipboard});
}
// The address menu: "Copy address" and "Paste and go", drawn by Lean in the chrome. Lean
// says when a press opens it (shellHit `menu`) and closes it on any other edit. Each frame
// carries the menu's action table for the page, which runs the action inside the tap's
// pointerup, since the clipboard wants a user gesture there; then it tells this loop.
let menuOps=false;
function openMenu(){
  if(!menuOps)return;
  if(!focused)focusAddress();
  edit('menu');
}
function closeMenu(){if(field.menu)edit('closeMenu');}
const menuControl=control=>control==='copyAddress'||control==='pasteGo';
/** The action table of the frame about to be posted: none with the menu closed. */
function menuTable(){
  if(!menuOps||!field.menu)return undefined;
  try{
    const actions=call('',{op:'shellActions',shell:shell(),width}).actions;
    return actions.length?actions:undefined;
  }catch{return undefined;}
}
/** What the page did with a menu button: Copy wrote the text; Paste and go read `text`. */
function menuDone(data){
  if(data.action!=='paste'){closeMenu();return;}
  const {go,clipboard:_,...next}=call('',{op:'shellEdit',shell:shell(),action:'pasteGo',text:data.text??''});
  field=next;
  if(go)goTo(go);else request();
}
// An address from the bar (Enter, or Paste and go): Lean routes it as typed.
function goTo(target){
  leaveAddress();
  const route=router.address({...site,address:target,base:doc.baseURL||doc.url,search:searchSetting});
  // A typed address reaches the system only as `:open URL`; here it is the Outside page, read
  // from nowhere, so its button is a second, explicit press (and an older engine's answer for
  // typed words, a search engine's address, is never fetched).
  if(route?.route==='system')show(outsidePage(route.url));
  else if(route)follow(route);else legacyGo(call('',{op:'shellSubmit',address:target}));
}
function menuPress(data,how){
  if(!menuOps)return;
  const answer=call('',{op:'shellHit',shell:shell(),x:data.x,y:data.y,width,how,touch:data.pointer==='touch'});
  if(answer.menu)openMenu();
}
function command(id,text=''){
  const answer=call('',{op:'command',command:id,textScalePercent:percent,zoomUnit:zoomUnit(),history:history.history,focused,
    tabs:tabs.length,active,scroll:Math.round(scroll),view:height,scrollLimit:Math.floor(scrollLimit()),scale});
  if(answer.target==='address'){if(!focused)focusAddress();edit(answer.action,text);return;}
  if(['back','forward','reload'].includes(answer.action)){if(answer.url)navigate(answer.url,false);history=answer;request();}
  zoomTo(answer.textScalePercent);
  if(answer.action==='focusAddress')focusAddress();
  if(answer.action==='newTab')newTab();
  if(answer.action==='closeTab')closeTab(active);
  // Lean answers the tab to show and the scroll for the tab and scroll keys (issue 1268):
  // an engine without them answers neither, and those keys do nothing.
  if(answer.tab!==undefined&&answer.tab!==active){keep();showTab(answer.tab);}
  if(answer.scrollTo!==undefined){closeMenu();if(answer.scrollTo!==scroll)scrollTo(answer.scrollTo);}
  if(answer.action==='stop'&&loading){serial++;loading=false;request();}
  if(answer.action==='reopenTab'){const tab=closedTabs.pop();if(tab){keep();tabs.push(tab);showTab(tabs.length-1);}}
  if(answer.refused)post({type:'error',error:answer.refused});
  // Find in page (Command-F, G) is in the desktop app so far; the Hub says so.
  if(['find','findNext','findPrevious'].includes(answer.action))post({type:'error',error:'Find in page is in the desktop app only, not yet on the Hub'});
  if(answer.action==='settings')navigate(settingsURL);
  if(answer.action==='console')openConsole();
  if(answer.action==='viewSource')viewSource();
  if(answer.action==='print')printNow();
}
function viewSource(){
  for(const item of doc.sources??[]){
    const source=call('',{op:'sourcePage',kind:item.kind,url:item.url,source:item.source}).source;
    const facts=call(source,{op:'inspect',url:item.url+'#source'});
    const page={url:item.url+'#source',title:facts.title,source,sources:[]};
    keep();tabs.push({doc:page,history:push({entries:[],index:0},page.url),scroll:0});showTab(tabs.length-1);
  }
}
// The FOAF graph is a page whose model and frames come from Lean's graph app.
function graphFrame(page,frame){
  page.graph.model=frame.model;
  if(frame.commands.includes('startClock')){page.graph.clock=true;page.graph.last=performance.now();tick();}
  if(frame.commands.includes('stopClock'))page.graph.clock=false;
  if(frame.commands.includes('render')){page.source=call('',{op:'graphPage',model:frame.model}).source;request();}
}
function graphInput(kind,a,b){
  try{graphFrame(doc,call('',{op:'graphEvent',model:doc.graph.model,kind,a,b,width,shell:shell()}));}
  catch(error){doc=refusal(doc.url,String(error.message??error));request();}
}
function tick(){
  if(ticking)return;ticking=true;
  setTimeout(()=>{ticking=false;
    const graph=doc?.graph;if(!graph?.clock)return;
    if(!drawing){const now=performance.now();graphInput(7,Math.min(1000,Math.floor(now-graph.last)),0);graph.last=now;}
    tick();
  },33);
}
// The FOAF graph is a page of the tab (issue 1268): it goes into the tab's history like any
// page, so back leaves it and forward comes back to it (WebRoute.history_roundtrip).
const graphURL='foafnaut://graph';
async function graphPage(){
  const {source:rdf}=await fetchText(pagesBase+'foaf-demo.ttl');
  const frame=call('',{op:'graphStart',rdf,width,height,shell:shell()});
  const page={url:graphURL,title:'FOAF graph',source:'',sources:[],graph:{model:frame.model,clock:false,last:0},start:frame};
  page.source=call('',{op:'graphPage',model:frame.model}).source;
  return page;
}
function keep(){tabs[active]={doc,history,scroll};}
function showTab(index){serial++;loading=false;setFocus(false);active=index;({doc,history,scroll}=tabs[index]);field=showURL(doc.url);request();startPendingScripts(doc);}
function newTab(){if(!home)return;keep();tabs.push({doc:home,history:push({entries:[],index:0},homeURL),scroll:0});showTab(tabs.length-1);focusAddress();}
// Closed tabs, the last one last, for Shift-Command-T (reopenTab).
const closedTabs=[];
function closeTab(index){if(tabs.length===1)return;keep();closedTabs.push(tabs[index]);if(closedTabs.length>25)closedTabs.shift();tabs.splice(index,1);showTab(Math.min(active>index?active-1:active,tabs.length-1));}
function setFocus(value){if(focused!==value){focused=value;post({type:'focus',focused});}}
// Lean selects the whole address when the bar takes the focus; typing then replaces it.
function focusAddress(){
  folded=0;
  try{const {clipboard:_,...next}=call('',{op:'shellEdit',shell:shell(),action:'focus',text:doc.url});field=next;}
  catch{field=showURL(doc.url);/* older engine: no selection */}
  setFocus(true);request();
}
function leaveAddress(){setFocus(false);field=showURL(doc.url);request();}
// The engine's limit for the layers on screen when the answer has layers (page-load.mjs, shared
// with the window); before, the Hub never read it.
function scrollLimit(){return scrollLimitOf(current?.doc===doc?current.answer?.layers:undefined,frame?.webRender.boxes,height,scale);}
// The request for a frame of this page at a scroll; its signature leaves the scroll out, so
// a band made at one scroll is known to be for the same state at another.
// zoomUnit: Lean lays the page out in CSS pixels (the window over the pixel ratio) and draws
// it at the ratio, so a 2x screen shows the layout of a 1x one, sharper (WebDocument, Device pixels).
const renderOptions=at=>({op:'render',...(checkMode?{}:{checks:false}),...pageLayoutFields(doc),...(doc.liberal&&!doc.diagnosticsSeen?{diagnostics:true}:{}),...animationOptions(doc),textScalePercent:percent,zoomUnit:zoomUnit(),shell:{...shell(),scroll:at},live:doc===checked,binary:true});
const signature=options=>JSON.stringify({...options,images:undefined,shell:{...options.shell,scroll:0,collapse:undefined}});
// The graph page keeps its document and changes its source: the band must be of this source.
const canShift=()=>!!(layerSurface&&current&&current.doc===doc&&current.source===doc.source&&current.width===width&&current.height===height&&current.sig===signature(renderOptions(scroll)));
// A band made ahead (prefetch) that shows this scroll for the state of now.
const swapReady=()=>!!(prefetched&&prefetched.doc===doc&&prefetched.source===doc.source&&prefetched.width===width&&prefetched.height===height
  &&L.keeps(prefetched.answer.layers,scroll)&&prefetched.sig===signature(renderOptions(scroll)));
function scrollBy(amount){
  // A folding chrome takes its rows from the scroll first: down folds it, up unfolds it.
  let refolded=false;
  if(folding()&&amount){
    const rows=foldRows(),before=folded;
    if(rows&&(amount<0||scrollLimit()>0)){folded=Math.max(0,Math.min(rows,folded+Math.round(amount)));amount-=folded-before;refolded=folded!==before;}
  }
  const want=scroll+Math.round(amount),next=Math.max(0,Math.min(scrollLimit(),want));
  // At the top or bottom: the page stops a touch fling there.
  if(next!==want&&!refolded)post({type:'edge',direction:Math.sign(amount)});
  if(next===scroll){
    if(refolded){if(canShift()){shiftPending=true;if(!drawing)draw();}else request();}
    return;
  }
  scrollTo(next);
}
/** Show the page at scroll `next` (backing px, within the limit): a composite inside the band. */
function scrollTo(next){
  const at=performance.now(),delta=next-scroll;scroll=next;
  // Scroll speed and direction (scroll_prefetch.ts trackMotion): when the next band is asked for.
  if(!motion||at-motion.at>250)motion={direction:Math.sign(delta),rowsPerMs:0,at};
  else{const instant=Math.abs(delta)/Math.max(1,at-motion.at),direction=Math.sign(delta);
    motion={direction,rowsPerMs:direction===motion.direction?(motion.rowsPerMs+instant)/2:instant,at};}
  // Inside the band on screen, a scroll only moves the composite: no Lean call. Past it, a
  // band made ahead for the same state is shown; with none, Lean makes one.
  if(canShift()||incoming){
    clearTimeout(bandTimer);
    shiftPending=true;
    if(!L.keeps((incoming??current.answer).layers,scroll)&&!swapReady()){dirty=true;bandWanted=true;}
    if(currentStamp!==undefined&&(pendingStamp===undefined||currentStamp<pendingStamp))pendingStamp=currentStamp;
    if(!drawing)draw();
  }else{bandWanted=layered!==false&&!!L;request();}
}
// The band for the frame on screen, made while the page is idle: from then on a scroll inside
// it is a composite. Its first answer also says whether this engine makes layers at all.
function scheduleBand(){
  clearTimeout(bandTimer);
  if(layered===false||!L||!doc||canShift()||doc.animation?.running)return;
  bandTimer=setTimeout(async()=>{
    if(drawing||dirty||shiftPending||canShift()||layered===false)return;
    const options=renderOptions(scroll),shownDoc=doc,at=scroll;
    let answer;
    try{answer=L.layersOf(render(doc.source,{...options,layers:true},width,height));}catch{return;}
    layered=!!answer;
    if(!answer||doc!==shownDoc||dirty)return;
    drawing=true;
    try{
      layerSurface??=await layerSurfaceFor();
      if(!layerSurface)return;
      // Into the layer textures only: the screen already shows this state.
      incoming=answer;
      await gpuFeed();
      await layerSurface.drawLayers(answer);
      current={answer,doc:shownDoc,source:shownDoc.source,width,height,sig:signature(options),fold:options.shell.collapse??0};
      shownOffset=L.clampOffset(answer.layers,at).offset;frame=answer.page;
      if(scroll!==at||current.fold!==foldNow())shiftPending=true;
      // The first band is the first answer that says the page has SVG animations.
      const clock=animationOf(shownDoc);clock.has=!!answer.layers.animations;clock.running=!!answer.layers.animating;
      if(clock.running&&doc===shownDoc){bandWanted=true;dirty=true;}
    }catch(error){console.warn('foafnaut: the band was not drawn:',String(error));current=undefined;}
    finally{drawing=false;incoming=undefined;}
    if(shiftPending||dirty)draw();
  },60);
}
// Near the edge of the keep range, or moving fast enough to pass it within two frames and the
// time of a band, Lean makes the next band while the page is otherwise idle. It runs on this
// thread, so it waits until no input is queued.
function schedulePrefetch(){
  clearTimeout(prefetchTimer);
  if(!canShift()||!motion||!motion.direction)return;
  const band=current.answer.layers,reach=L.keepReach(band),down=motion.direction>0,limit=scrollLimit();
  if(reach<=0||!L.keeps(band,scroll)||(down?band.keepTo>=limit:band.keepFrom<=0))return;
  const distance=down?band.keepTo-scroll:scroll-band.keepFrom;
  if(distance>256&&motion.rowsPerMs*(2*1000/60+bandMs)<distance)return;
  const target=Math.max(0,Math.min(limit,down?band.keepTo+reach:band.keepFrom-reach));
  if(prefetched&&prefetched.doc===doc&&prefetched.target===target&&prefetched.sig===current.sig)return;
  prefetchTimer=setTimeout(()=>{
    if(drawing||dirty||shiftPending||!canShift())return;
    const options=renderOptions(target),sig=signature(options);
    if(sig!==current.sig)return;
    try{
      const answer=L.layersOf(render(doc.source,{...options,layers:true},width,height));
      if(answer)prefetched={answer,target,sig,doc,source:doc.source,width,height,fold:options.shell.collapse??0};
    }catch{/* the ordinary frame path answers at the edge */}
  },20);
}
function shellCommand(name,argument){
  if(name==='back')command(6);else if(name==='forward')command(7);else if(name==='reload')command(8);
  else if(name==='new')newTab();else if(name==='close')closeTab(active);
  else if(name==='home')navigate(homeURL);else if(name==='source')viewSource();
  else if(name==='graph')navigate(graphURL);
  else if(name==='theme'){theme=argument||(theme==='dark'||(theme==='next'&&systemDark)?'light':'dark');request();browserState?.settings({theme}).catch(()=>{});}
  else if(name==='classic'){
    // The settings checkbox: foafnaut://classic/on, /off, or a toggle with no argument.
    classicUI=argument==='on'?true:argument==='off'?false:!classicUI;folded=0;
    browserState?.settings({classicUI}).catch(()=>{});
    if(doc?.url===settingsURL)navigate(settingsURL,false);else request();
  }
  else if(name==='zoom')zoomCommand(argument);
  else if(name==='scripts'&&planOp){
    // The page script engine: Lean checks the name; pages opened after it use it.
    try{scriptSetting=call('',{op:'scriptSetting',setting:argument}).setting;browserState?.settings({scripts:scriptSetting}).catch(()=>{});
      if(doc?.url===settingsURL)navigate(settingsURL,false);else request();}
    catch(error){doc=refusal('foafnaut://scripts/'+argument,String(error.message??error));request();}
  }
  else if(name==='liberal'){
    // The settings checkbox: foafnaut://liberal/on, /off, or a toggle. Pages load in the new mode from now on.
    liberal=argument==='on'?true:argument==='off'?false:!liberal;
    browserState?.settings({liberal}).catch(()=>{});
    if(doc?.url===settingsURL)navigate(settingsURL,false);
  }
  else if(name==='encoding'){
    // The default for pages that declare no encoding: Lean checks the value; pages opened after it use it.
    try{encodingSetting=call('',{op:'encodingSetting',setting:argument}).setting;browserState?.settings({encoding:encodingSetting}).catch(()=>{});
      if(doc?.url===settingsURL)navigate(settingsURL,false);else request();}
    catch(error){doc=refusal('foafnaut://encoding/'+argument,String(error.message??error));request();}
  }
  else if(name==='search-engine'){
    // Lean reads the choice (an engine of its list, an address with %s, or none). A link gives
    // this command only on the Settings page (WebRoute.settingsOnly); the bar may type it.
    try{searchSetting=call('',{op:'searchSetting',setting:argument}).setting;browserState?.settings({search:searchSetting}).catch(()=>{});
      if(doc?.url===settingsURL)navigate(settingsURL,false);else request();}
    catch(error){doc=refusal('foafnaut://search-engine/'+argument,String(error.message??error));request();}
  }
  else if(['bookmarks','history'].includes(name))navigate('foafnaut://'+name);
  else if(['bookmark','unbookmark','pod','sync'].includes(name))stateCommand(name,argument);
  else if(name==='wasm')navigate(wasmURL+(argument?'/'+argument:''));
  else if(name==='sparql')navigate(sparqlURL+(argument?'/'+argument:''));
  else if(name==='sparql-step')navigate(doc?.next??sparqlURL);
  else navigate(settingsURL);
}
// :bookmark [tags], :unbookmark, :pod URL. :sync needs the LWS client in the page, which the Hub
// does not load yet; the native browser syncs.
async function stateCommand(name,argument){
  try{
    if(!browserState)throw Error(`Browser state is off: ${stateReason}`);
    if(name==='bookmark')await browserState.bookmark(doc.url,doc.title??'',argument?argument.split(',').map(t=>t.trim()).filter(Boolean):undefined);
    else if(name==='unbookmark')await browserState.unbookmark(doc.url);
    else if(name==='pod'){await browserState.settings({remotePod:argument});return;}
    else throw Error('Sync with a pod runs in the native browser; the Hub keeps its state in this browser only.');
    navigate('foafnaut://bookmarks');
  }catch(error){doc=refusal('foafnaut://'+name,String(error.message??error));request();}
}
async function openState(){
  const stateCall=(op,request)=>call('',{...request,op});
  const available=await stateAvailable(stateCall);
  if(!available.available){stateReason=available.reason;return;}
  let store;try{store=await indexedDbStore();}catch{store=memoryStore('/','this tab only (no IndexedDB)');}
  browserState=createBrowserState({call:stateCall,store});stateReason='';
  const saved=await browserState.read();
  if(saved.settings){theme=saved.settings.theme;percent=saved.settings.textZoom;
    // An engine from before the setting does not keep it: the classic chrome then.
    if(typeof saved.settings.classicUI==='boolean')classicUI=saved.settings.classicUI;
    if(typeof saved.settings.scripts==='string')scriptSetting=saved.settings.scripts;
    if(typeof saved.settings.liberal==='boolean'&&!strictParam)liberal=saved.settings.liberal;
    if(typeof saved.settings.encoding==='string')encodingSetting=saved.settings.encoding;
    if(typeof saved.settings.search==='string')try{searchSetting=call('',{op:'searchSetting',setting:saved.settings.search}).setting;}catch{searchSetting='';}
    if(doc?.url===settingsURL)navigate(settingsURL,false);else request();}
}
// Lean's route for a link or an address (link-route.mjs), done as it says. This host tests
// no URL: a refused link shows Lean's reason and stays out of the history.
function follow(route){
  if(!route)return;
  if(route.route==='command')shellCommand(route.name,route.argument);
  else if(route.route==='system'||route.route==='outside')offSiteGo(route.url);
  else if(route.route==='refuse')show(refusal(route.url,route.reason),false);
  else navigate(route.url);
}
// A link or an address of another site (Lean's route "outside", and "system" for the press of
// the Outside page's button, which Lean answers only when the request's `outside` is that
// page's address). It never leaves Foafnaut by
// itself (owner, 2026-11-16): the page opens in the tab from the Hub's copy or from a direct
// read the site allows (copies.mjs fetchOutside); else the tab shows outsidePage, whose one
// button is a link to the same address. Only a press on that button, while that page is
// shown, hands the address to the host browser (browser.mjs, window.open). Mail and phone
// links (mailto:, tel:, sms:) get the same page.
function offSiteGo(url){outsideGo(url,true);}
function outsideGo(url,press){
  if(press&&doc?.outside===url){post({type:'open',url});return;}
  if(/^https?:/i.test(url))navigate(url,press);
  else show(outsidePage(url),press);
}
// The Outside page, as Lean writes it (WebShell.outsidePage); an engine from before the op
// gets the page this file wrote before it (legacyOutsidePage).
const outsidePage=url=>{
  try{
    const answer=call('',{op:'outsidePage',url,hub:true,textnaut:url.startsWith(hubTextnaut)});
    return {url,title:answer.title,outside:url,source:answer.source,sources:[{kind:'Generated page',url,source:answer.source}]};
  }catch{return legacyOutsidePage(url);}
};
const legacyOutsidePage=url=>{
  const text=value=>String(value).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/"/g,'&quot;');
  const web=/^https?:/i.test(url),hub=url.startsWith(hubTextnaut);
  const why=hub?'<p>Textnaut has its own page on the Hub; it does not open inside this one.</p>'
    :web?'<p>The browser this page runs in lets a page read another site only when that site allows it (cross-origin rules, CORS), and this one does not. The Hub keeps copies of some openly licensed pages, but not of this one. The Foafnaut app on a computer, and Textnaut in a terminal, read it directly.</p>'
    :'<p>This address belongs to another program (mail, phone or messages), which this page can not open by itself.</p>';
  const source='<!doctype html><html lang="en"><head><meta charset="utf-8"><title>Another site</title>'+
    '<style>body{margin:24px;font-family:system-ui,sans-serif;font-size:16px;line-height:24px;color:#1f2328;background:#f7f8fb}'+
    'h1{margin:0 0 12px;font-size:22px;line-height:30px;color:#184078}p{margin:0 0 12px;max-width:640px}.url{font-family:monospace;overflow-wrap:anywhere;color:#3b4652}'+
    '.go{display:inline-block;margin-top:8px;padding:10px 18px;border-radius:20px;background:#0b57d0;color:#ffffff;font-weight:bold;text-decoration:none}</style></head><body>'+
    `<h1>${hub?'Textnaut opens in its own page':web?'This site can not be read from inside the Hub page':'This link opens another program'}</h1>`+
    `<p class="url">${text(url)}</p>${why}`+
    `<p><a class="go" href="${text(url)}">Open in a new browser tab</a></p>`+
    '<p>Back (the arrow, or Command-Left) returns to the page before.</p></body></html>';
  return {url,title:'Another site',outside:url,source,sources:[{kind:'Generated page',url,source}]};
};
// An address typed in the bar, with an engine from before the route op (issue 1274).
function legacyGo(answer){
  if(answer.go==='command')shellCommand(answer.name,answer.argument);
  else if(answer.url?.startsWith('foafnaut:'))navigate(answer.url);
  // The system only by a press: an older engine's "system" (a search engine's address for
  // typed words) is the Outside page, never fetched.
  else if(answer.go==='system')show(outsidePage(answer.url));
  else if(!answer.url.startsWith(siteOrigin))offSiteGo(answer.url);
  else navigate(answer.url);
}
function chrome(control){
  const [name,index]=control.split(':');
  if(name==='back')command(6);else if(name==='forward')command(7);else if(name==='reload')command(8);
  else if(name==='settings')navigate(settingsURL);else if(name==='home')navigate(homeURL);else if(name==='source')viewSource();
  else if(name==='address')focusAddress();else if(name==='newTab')newTab();
  else if(name==='tab'&&Number(index)!==active){keep();showTab(Number(index));}
  else if(name==='close')closeTab(Number(index));
  else if(name==='tabs'){keep();showTab((active+1)%tabs.length);}
  else if(name==='expand')unfold();
}
function hit(x,y){
  // With layers, links are in the rows of the page band: the composite maps the window row to them.
  if(current&&frame===current.answer.page)y=y-current.answer.layers.top+shownOffset;
  const pointer=module.ccall('web_render_hit','number',['string','number','number','number','number'],[JSON.stringify(frame.webRender.links??[]),frame.width,frame.height,x,y]);
  try{return JSON.parse(module.UTF8ToString(pointer));}finally{module.ccall('web_render_free',null,['number'],[pointer]);}
}
/** The fold the shell sends now: 0 with the classic chrome. */
const foldNow=()=>folding()?foldPercent():0;
function request(){dirty=true;if(currentStamp!==undefined&&(pendingStamp===undefined||currentStamp<pendingStamp))pendingStamp=currentStamp;if(!drawing)draw();}
async function draw(){
  drawing=true;
  while(dirty||shiftPending){
    // Past the band, the frame path below shows a band made ahead, or asks Lean for one.
    if(!dirty&&canShift()&&L.keeps(current.answer.layers,scroll)){await shift();continue;}
    dirty=false;shiftPending=false;
    const start=performance.now(),inputAt=pendingStamp,shown=doc;pendingStamp=undefined;
    const calls=leanRenders;
    const clock=animationOf(doc);
    if(clock.running)clock.time=Math.round(performance.now()-clock.epoch);
    try{
      // A page already on screen had Lean's full probe set on its first frame.
      const options=renderOptions(scroll),wantLayers=layered!==false&&bandWanted;bandWanted=false;
      let next,layers,swapped=false,fold=options.shell.collapse??0;
      if(layered&&swapReady()){layers=prefetched.answer;fold=prefetched.fold;prefetched=undefined;swapped=true;}
      else{
        next=render(doc.source,wantLayers?{...options,layers:true}:options,width,height);
        noteDiagnostics(doc,next);
        if(next?.wantsSerif===true)wantSerif();
        if(next?.wantsMono===true)wantMono();
        // An engine with no layers answers one frame: this page then draws frames as before.
        if(wantLayers){layers=L.layersOf(next);layered=!!layers;}
      }
      checked=doc;
      const laid=performance.now();
      if(!swapped)bandMs=laid-start;
      phase('firstLayout');
      let rgba,pixelHash,gpuMs,path;
      // The layer surface draws every frame when this engine makes layers or may (the first
      // frame comes before its band says), with one device for the canvas.
      if(layers||layerSurface||layered!==false||cpuMode){
        // With no canvas in this thread, each frame is read back and the page paints it.
        layerSurface??=await layerSurfaceFor();
        if(!layerSurface)throw Error(cpuMode?'This browser can not show the CPU frames.':'A WebGPU adapter is unavailable in this browser.');
        let pixels;
        if(layers){
          incoming=layers;
          await gpuFeed();
          await layerSurface.drawLayers(layers);
          const {offset}=L.clampOffset(layers.layers,scroll);
          pixels=await layerSurface.composite(width,height,offset);
          current={answer:layers,doc,source:doc.source,width,height,sig:signature(options),fold};shownOffset=offset;frame=layers.page;
          clock.has=!!layers.layers.animations;clock.running=!!layers.layers.animating;
          // The next animation frame, after this one is posted.
          if(clock.running){const page=doc;setTimeout(()=>{if(doc===page&&page.animation?.running){bandWanted=true;request();}},1);}
          path=swapped?'band':'layers';
          // A band made at another fold: the chrome layer is drawn again at the next shift.
          if(fold!==foldNow())shiftPending=true;
        }else{pixels=await layerSurface.drawSingle(next);frame=next;path='frame';}
        pixelHash=pixels?L.hashPixels(pixels):undefined;
        if(!surfaceCanvas){rgba=pixels;path+='-readback';}
      }else if(surfaceCanvas){
        // Straight to the canvas: no readback unless ?check=surface asked for it.
        surface??=await createSurface(surfaceCanvas,{check:checkMode,waitForGpu:statsMode});
        if(!surface)throw Error('A WebGPU adapter is unavailable in this browser.');
        const result=await surface.draw(next);
        pixelHash=result.pixelHash||undefined;gpuMs=Math.round(result.gpuMs);frame=next;path='surface';
      }else{
        if(session&&(typeof session.update!=='function'||!(await session.update(next)))){session.close();session=undefined;}
        session??=await createSession(next,'svg-offscreen');
        if(!session)throw Error('A WebGPU adapter is unavailable in this browser.');
        rgba=await session.draw();
        if(hashPixels)pixelHash=hashPixels(rgba);
        frame=next;path='readback';
      }
      const done=performance.now();incoming=undefined;
      phase('firstFrame');
      axFrame();post({type:'frame',width,height,title:shown.title,rgba:rgba?.buffer,presented:!rgba,inputAt,actions:menuTable(),
        stats:{path,...(cpuMode?{cpu:true}:{}),layoutMs:Math.round(lastLayoutMs=laid-start),drawMs:Math.round(done-laid),gpuMs,totalMs:Math.round(done-start),
          pixelHash,primitives:frame.primitiveCount,url:shown.url,address:field.address,scroll,tabs:tabs.length,theme,percent,
          leanRenders:leanRenders-calls,leanCalls,chromeRenders,collapse:foldNow(),...(statsMode&&layerSurface?.lastDraw?{draws:layerSurface.lastDraw,surface:layerSurface.stats}:{}),rows:Math.round(frame.data.length/4),scripts:{...scriptStats},...(current?{bandTop:current.answer.layers.bandTop,offset:shownOffset}:{}),
          // For hub_links_check.mjs: the links of a one-frame view, and who routes them.
          ...(statsMode&&layered===false?{links:frame.webRender.links,routes:router.lean?'lean':'unavailable'}:{})}},rgba?[rgba.buffer]:[]);
      if(!phasesPosted){phasesPosted=true;post({type:'phases',phases});firstFrameSeen();}
      if(shown.afterFrame){const start=shown.afterFrame;shown.afterFrame=undefined;setTimeout(start,16);}
    }catch(error){
      incoming=undefined;
      session?.close();session=undefined;
      try{surface?.close();}catch{/* the frame is over */}surface=undefined;
      try{layerSurface?.close();}catch{/* the frame is over */}layerSurface=undefined;current=undefined;prefetched=undefined;
      if(doc.title==='Page refused'){post({type:'error',error:String(error.message??error)});break;}
      doc=refusal(doc.url,String(error.message??error));dirty=true;
    }
  }
  drawing=false;
  schedulePrefetch();scheduleBand();schedulePrint();
}
// A scroll inside the band on screen: the composite at the new offset, with no Lean call.
async function shift(){
  shiftPending=false;
  const start=performance.now(),inputAt=pendingStamp;pendingStamp=undefined;
  try{
    // The fold changed: Lean draws the chrome layer alone (no layout, no page band) and
    // the composite takes its new top.
    const fold=foldNow();let chromeMs;
    if(current.fold!==fold){
      const at=performance.now(),held=current;
      const answer=render('',{op:'chromeLayer',shell:shell(),binary:true,live:doc===checked},width,height,true);
      await layerSurface.setChrome(answer.chrome,answer.top);
      if(current===held){current={...current,answer:{...current.answer,chrome:answer.chrome,layers:{...current.answer.layers,top:answer.top}},fold};}
      chromeMs=Math.round(performance.now()-at);
    }
    const {offset}=L.clampOffset(current.answer.layers,scroll);
    const pixels=await layerSurface.composite(width,height,offset);
    shownOffset=offset;
    const done=performance.now(),rgba=surfaceCanvas?undefined:pixels;
    axFrame();post({type:'frame',width,height,title:doc.title,rgba:rgba?.buffer,presented:!rgba,inputAt,actions:menuTable(),
      stats:{path:surfaceCanvas?'shift':'shift-readback',layoutMs:0,drawMs:Math.round(done-start),totalMs:Math.round(done-start),pixelHash:pixels?L.hashPixels(pixels):undefined,
        primitives:0,url:doc.url,address:field.address,scroll,tabs:tabs.length,theme,percent,leanRenders:0,leanCalls,chromeRenders,collapse:fold,chromeMs,scripts:{...scriptStats},top:current.answer.layers.top,rows:Math.round(current.answer.page.data.length/4),bandTop:current.answer.layers.bandTop,offset}},rgba?[rgba.buffer]:[]);
  }catch(error){
    console.warn('foafnaut: composite failed, drawing a Lean frame:',String(error));
    try{layerSurface?.close();}catch{/* gone */}layerSurface=undefined;current=undefined;dirty=true;
  }
}
// The page asks first whether this worker can draw to an OffscreenCanvas with WebGPU,
// because a canvas can be handed over once.
async function hello(data){
  // The page asked for: its fetch starts now, beside the engine's.
  const first=pageURL(data?.page);if(first)fetchEarly(first,'text');
  let surfaceOk=false;
  try{
    const transport=await import('../html-webgpu/runtime/gpu-transport.mjs');
    surfaceOk=inWorker&&typeof transport.createSurfaceSession==='function'&&typeof OffscreenCanvas==='function'
      &&!!navigator.gpu&&!!new OffscreenCanvas(1,1).getContext('webgpu');
  }catch{surfaceOk=false;}
  post({type:'caps',surface:surfaceOk});
}
// The engine from the module compiled while it downloaded (engineCompiled). The loader is
// given the compiled module; with none, it fetches and compiles as before.
async function startEngine(createModule){
  let compiled;
  try{compiled=await engineCompiled;}catch(error){console.warn('foafnaut: the engine module did not compile early:',String(error));}
  if(!compiled)return createModule();
  let fail;const failed=new Promise((_,reject)=>{fail=reject;});
  return Promise.race([failed,createModule({instantiateWasm(imports,done){
    WebAssembly.instantiate(compiled,imports).then(instance=>{
      // The instance's own export says how many arguments the bytes font call takes (a Wasm
      // function's length is its parameter count): five is the engine with the fallback
      // argument, so even the first font goes in as bytes, with no Base64 (issue 1274).
      if(instance.exports.web_document_font_call_bin?.length===5)fontBytesTakeFallback=true;
      done(instance,compiled);},fail);return {};}})]);
}
async function start(data){
  systemDark=data.dark===true;
  ({width,height,scale}=data);
  // Page text in CSS pixels, as a browser has it: the canvas is in device pixels, so the
  // starting text zoom follows the pixel ratio: twice a usual browser's text (200 on a 1x
  // screen, 600 on a 3x phone; WebSelection.defaultPercent). It was 150 times the ratio.
  // A saved zoom still wins.
  percent=Math.max(50,Math.round(200*scale/5)*5);
  checkMode=data.check===true;statsMode=data.stats===true;
  if(data.strict===true){strictParam=true;liberal=false;}
  // ?layers=0: one Lean frame for each scroll, as before the two-layer view.
  if(data.layers===false)layered=false;
  const gpuReady=gpuAdapter();
  const wanted=pageURL(data.page)??(data.page==='sparql'?sparqlURL:undefined)??(data.page==='wasm'||/^wasm\/[a-z0-9-]+\.wasm(#[A-Za-z0-9_-]+)?$/.test(data.page??'')?'foafnaut://'+data.page:undefined);
  // The page's fallback fonts start to come with the page, beside the engine.
  if(wanted?.startsWith('http'))fetchEarly(wanted,'text').then(page=>fontsWanted(page.source)).catch(()=>{});
  const [{default:createModule},transport]=await Promise.all(runtimeModules);
  try{L=await layersModule;}catch(error){layered=false;console.warn('foafnaut: no layers:',String(error));}
  module=await startEngine(createModule);phase('engineReady');
  // No WebGPU: an engine that answers cpuInfo draws every frame on the CPU; with an older
  // engine the Hub says, as before, that it needs WebGPU.
  if(!await gpuReady){
    if(!L||!cpuEngine()||typeof L.createCpuLayerSurface!=='function')throw Error('This browser does not provide WebGPU.');
    cpuMode=true;console.warn('foafnaut: no WebGPU adapter; Lean draws the frames on the CPU');
  }
  createSession=transport.createOffscreenSession;renderOffscreen=transport.render;hashPixels=transport.hashPixels;
  if(data.canvas&&typeof transport.createSurfaceSession==='function'){surfaceCanvas=data.canvas;createSurface=transport.createSurfaceSession;}
  await loadFont();phase('fontReady');
  giveSerif();
  home=await prepare(homeURL);
  // A page asked for in the address is the first frame: the demo index is not drawn first.
  let first=home;
  // A # address that the link rules load in the tab is the first frame too; any other route
  // (a command, a refusal, another site) is handled by visit() once the tab is ready.
  let fromAddress;
  if(data.address){try{const route=router.route({...site,href:data.address,base:homeURL});
    if(route&&!['system','outside','command','refuse'].includes(route.route))fromAddress=route.url;}catch{}}
  const opening=fromAddress??wanted;
  if(opening){try{first=await pageFor(opening);}catch(error){first=refusal(opening,String(error.message??error));}}
  phase('pageReady');
  history=push({entries:[],index:0},homeURL);
  if(first!==home){history=push(history.history,first.url);pages++;}
  doc=first;field=showURL(first.url);tabs.push({doc,history,scroll:0});
  // The page keeps the keys of Lean's table for a host with no menu, and needs them at once.
  // An engine from before these ops (issue 1268) has no key table and no address edits.
  try{post({type:'keys',table:call('',{op:'keyTable',platform:data.platform==='mac'?'mac':'other'})});}catch{/* older engine */}
  // Back and forward swipes (WebGesture.lean): asked once; an engine without the op has none.
  try{gestures=call('',{op:'gesture',action:'info'});post({type:'gestures',edgeZone:gestures.edgeZone,holdMs:gestures.actions?.includes('hold')?gestures.holdMs:0});}catch{gestures=undefined;}
  // The address menu (WebShell.menuActions): asked once; an engine without the op has none.
  try{menuOps=Array.isArray(call('',{op:'shellActions',shell:{},width:1}).actions);}catch{menuOps=false;}
  ready=true;
  openState().then(()=>{if(first!==home&&!first.title?.startsWith('Page refused'))browserState?.visit(first.url,first.title??'',homeURL).catch(()=>{});})
    .catch(error=>{stateReason=String(error.message??error);});
  // A new window starts in the address bar with the address selected (issue 1268).
  if(data.address&&!fromAddress)visit(data.address);
  else if(opening){request();startPendingScripts(first);}else focusAddress();
  for(const message of early.splice(0))receive(message);
}
// Printing (issue 1268). The canvas is drawn by WebGPU and does not print, so the page
// prints images that Lean draws: Lean lays the current document out for the paper with the
// print media rules and says where the pages break (op printLayout); it draws each page
// (render with printPage); the GPU reads it back and it becomes a PNG. The page only places
// the images in its print-only container (browser.mjs). The paper is A4 inside 36-point
// margins (index.njk @page), at 2 device pixels a point; CSS text is 150% at the default
// text zoom, so 16 CSS pixels print as 12 points, as in the native browser (native_print.ts).
// The browser's own print (menu, share sheet) can not wait for this worker, so the pages
// of the document on screen are made ahead, one Lean call at a time, after the page has
// been idle for a while; any input puts the work off again. Until they are ready, an image
// of the view on screen prints instead. Command/Control+P (Lean's key table, command 18)
// waits for the pages and then prints. An engine without printLayout prints the view only.
const PRINT_POINTS=[523,769],PRINT_PIXELS_PER_POINT=2,PRINT_MAX_PAGES=30,PRINT_IDLE_MS=1500,PRINT_VIEW_IDLE_MS=400;
const printWidth=PRINT_POINTS[0]*PRINT_PIXELS_PER_POINT,printHeight=PRINT_POINTS[1]*PRINT_PIXELS_PER_POINT;
let printOps,printJob,printTimer,printBusy=false,printWanted=false;
/** This engine paginates for print: it answers printLayout (asked once). */
function hasPrintOps(){
  if(printOps===undefined){
    try{printOps=Array.isArray(call('<!doctype html><html><head><title>print</title></head><body><p>print</p></body></html>',
      {op:'printLayout',url:pagesBase+'print-probe.html',media:'print',textScalePercent:150},printWidth,printHeight,false).pages);}
    catch{printOps=false;}
  }
  return printOps;
}
/** The text zoom on paper: three quarters of the zoom on screen for one device pixel, so 150
 * at the default (200 on screen) as before the larger screen default. */
const printPercent=()=>Math.max(50,Math.min(1000,Math.round(percent*3/4/scale/5)*5));
// The prepared pages are of this document, its source, its scripts' DOM changes, text zoom and
// theme. While Command/Control+P waits, script changes do not start them again.
const printFits=job=>!!job&&job.doc===doc&&job.source===doc.source&&(printWanted||job.commands===doc.commands)&&job.percent===percent&&job.scale===scale&&job.theme===theme;
function printOptions(){
  return {...pageLayoutFields(doc),textScalePercent:printPercent(),media:'print'};
}
async function printPNG(frame){
  const rgba=frame.pixels??await renderOffscreen(frame,'svg-offscreen');
  if(!rgba)throw Error('A WebGPU adapter is unavailable in this browser.');
  const canvas=new OffscreenCanvas(frame.width,frame.height);
  canvas.getContext('2d').putImageData(new ImageData(new Uint8ClampedArray(rgba.buffer,rgba.byteOffset,rgba.byteLength),frame.width,frame.height),0,0);
  return canvas.convertToBlob({type:'image/png'});
}
/** Tell the page what it can print now. */
function printPost(go=false){
  const job=printJob;
  post({type:'print',go,ready:!!job?.done,pages:job?.done?job.pages:[],total:job?.total??0,
    view:job?.view?.blob,viewOnly:!!job?.viewOnly,width:printWidth,height:printHeight,
    viewWidth:job?.view?.width,viewHeight:job?.view?.height,error:job?.error,longestStepMs:job?.longest??0});
}
/** The view image is made sooner after the page settles than the pages: it costs one draw. */
const printViewStale=()=>!printFits(printJob)||!printJob.done&&(!printJob.view||printJob.view.scroll!==scroll||printJob.view.width!==width||printJob.view.height!==height);
function schedulePrint(delay){
  clearTimeout(printTimer);
  if(!ready||typeof OffscreenCanvas!=='function')return;
  delay??=printViewStale()?PRINT_VIEW_IDLE_MS:PRINT_IDLE_MS;
  printTimer=setTimeout(printStep,printWanted?0:delay);
}
/** True while the page animates: Lean's animation clock runs, or its scripts wake again
 * within the idle time (requestAnimationFrame, a short timer). Such a page is not idle, so the
 * print pages are not made ahead: each step is a whole-page draw and a readback, and on the
 * Spinal Tap page one held the zoom for 1.6 s (issue 450). An explicit print goes on. */
function pageAnimating(){
  if(doc?.animation?.running)return true;
  const script=doc?.script,wake=script?.turn?.nextWake;
  return typeof wake==='number'&&wake-(performance.now()-script.epoch)<PRINT_IDLE_MS;
}
/** One step of the print work: the view image, the page breaks, or one page. */
async function printStep(){
  if(printBusy||!ready||!doc)return;
  if(!printWanted&&(drawing||dirty||shiftPending||pendingMove||pendingScroll||pageAnimating())){schedulePrint();return;}
  if(!printFits(printJob)){
    printJob={doc,source:doc.source,commands:doc.commands,percent,scale,theme,pages:[],breaks:undefined,total:0,done:false,viewOnly:false};
    printPost();
  }
  const job=printJob;
  // An engine with no print ops prints the view: it follows the scroll.
  if(job.done&&job.viewOnly&&!job.error&&job.view&&(job.view.scroll!==scroll||job.view.width!==width||job.view.height!==height))job.done=false;
  if(job.done){if(printWanted){printWanted=false;printPost(true);}return;}
  printBusy=true;let viewMade=false;const began=performance.now();
  try{
    if(!job.view||(job.view.scroll!==scroll||job.view.width!==width||job.view.height!==height)&&!printWanted){
      // The view on screen, chrome and all: the layout is the one on screen, so Lean only draws.
      const at=scroll,w=width,h=height;
      const frame=render(doc.source,{...renderOptions(at),live:false,checks:false},w,h,false,false);
      job.view={blob:await printPNG(frame),scroll:at,width:w,height:h};viewMade=true;
      if(!hasPrintOps()){job.viewOnly=true;job.done=true;}
    }else if(!job.breaks){
      const layout=call(doc.source,{...printOptions(),op:'printLayout'},printWidth,printHeight,false);
      job.total=layout.pages.length;job.breaks=layout.pages.slice(0,PRINT_MAX_PAGES);
    }else{
      const [top,rows]=job.breaks[job.pages.length];
      const frame=render(doc.source,{...printOptions(),op:'render',binary:true,checks:false,printPage:[top,rows]},printWidth,printHeight,false,false);
      job.pages.push(await printPNG(frame));
    }
    if(job.breaks&&job.pages.length>=job.breaks.length)job.done=true;
  }catch(error){
    // A page Lean or the GPU could not draw: the view prints, with the reason.
    job.error=String(error.message??error);job.viewOnly=true;job.done=true;
  }finally{printBusy=false;job.longest=Math.max(job.longest??0,Math.round(performance.now()-began));}
  if(job!==printJob)return schedulePrint();
  if(job.done&&printWanted){printWanted=false;printPost(true);return;}
  if(job.done||viewMade)printPost();
  if(!job.done)schedulePrint(printWanted?0:30);
}
/** Command 18: the pages of this document, then the host's print. */
function printNow(){
  // With no OffscreenCanvas there are no images: the host prints what it can.
  if(typeof OffscreenCanvas!=='function'){printPost(true);return;}
  printWanted=true;
  post({type:'print-status',preparing:!(printFits(printJob)&&printJob.done)});
  schedulePrint(0);
}
// Back and forward swipes. Lean (WebGesture.lean, op gesture) says what
// a touch from the window's edge or a trackpad's horizontal swipe means; the worker puts
// its hint in the shell, where WebShell draws the arrow, and goes back or forward when it
// says so. A trackpad gesture has no end on the web: 160 ms with no wheel event ends it
// (its momentum included). The page keeps wheel events from the host browser, so the host's
// own swipe never navigates as well.
let gestures,swipeHint=0,wheelSum,wheelTimer;
const wheelIdleMs=160;
function setHint(value){if(value!==swipeHint){swipeHint=value;request();}}
function gestureAnswer(answer){
  setHint(answer.navigate?0:answer.hint);
  if(answer.navigate)command(answer.direction==='back'?6:7);
}
function swipe(data){
  if(!gestures)return;
  if(data.phase==='cancel'){setHint(0);return;}
  const answer=call('',{op:'gesture',action:'touch',width:data.width,startX:data.startX,startY:data.startY,x:data.x,y:data.y,
    vx:data.vx??0,fingers:1,ended:data.phase==='end'});
  if(data.phase==='end'){gestureAnswer({...answer,hint:0});return;}
  post({type:'swipe',id:data.id,phase:answer.phase});
  setHint(answer.hint);
}
function wheel(data){
  if(!gestures)return;
  clearTimeout(wheelTimer);
  wheelTimer=setTimeout(()=>{
    const sum=wheelSum;wheelSum=undefined;
    if(sum)gestureAnswer({...call('',{op:'gesture',action:'wheel',dx:Math.round(sum.dx),dy:Math.round(sum.dy),ended:true}),hint:0});
  },wheelIdleMs);
  wheelSum??={dx:0,dy:0};
  wheelSum.dx+=data.dx;wheelSum.dy+=data.dy;
  setHint(call('',{op:'gesture',action:'wheel',dx:Math.round(wheelSum.dx),dy:Math.round(wheelSum.dy),ended:false}).hint);
}
function flush(){
  const move=pendingMove,scrolled=pendingScroll;pendingMove=pendingScroll=undefined;
  if(move)handle(move);
  if(scrolled)handle(scrolled);
}
function receive(data){
  if(data.type==='hello'){hello(data);return;}
  if(data.type==='start'){start(data).catch(error=>post({type:'error',error:String(error.message??error)}));return;}
  if(!ready){early.push(data);return;}
  // Input puts off the print pages made ahead (an explicit print goes on).
  if(!printWanted)schedulePrint();
  if(data.type==='move'||data.type==='scroll'){
    if(data.type==='move')pendingMove=data;
    else pendingScroll=pendingScroll?{...data,amount:pendingScroll.amount+data.amount,t:pendingScroll.t}:data;
    if(!flushPort){flushPort=new MessageChannel();flushPort.port1.onmessage=flush;}
    flushPort.port2.postMessage(0);
    return;
  }
  flush();handle(data);
}
function handle(data){
  currentStamp=data.t;
  try{apply(data);}finally{currentStamp=undefined;}
}
// Accessibility (HTML/AccessibleTree.lean; accessibility-mirror.mjs on the page thread). A web
// page can not see whether a screen reader runs, so a person turns this on (message
// `accessibility`); until then no tree is asked for. Then, after each frame, the engine's tree
// of the page on screen goes to the page thread as the engine wrote it. For the layout of its
// last tree the engine answers `unchanged` and makes none: a scroll only moves the elements.
let axOn=false,axSerial=0,axDoc,axTimer=0,axShown=false;
function axTell(){if(axOn&&axShown&&!axTimer)axTimer=setTimeout(()=>{axTimer=0;axSend();},0);}
// A frame is about to be posted: its page is the one a tree is asked for.
function axFrame(){axShown=true;axTell();}
function axSend(){
  if(!axOn||!doc||typeof doc.source!=='string')return;
  try{
    const started=performance.now();
    const answer=call(doc.source,{...renderOptions(scroll),op:'accessibilityTree',web:true,since:axDoc===doc?axSerial:0},width,height);
    if(!answer.unchanged){axSerial=answer.serial;axDoc=doc;}
    post({type:'accessibility',answer,ms:Math.round((performance.now()-started)*10)/10});
  }catch(error){
    // An engine with no such op: said once, and no more trees are asked for.
    axOn=false;post({type:'accessibility',error:String(error?.message??error)});
  }
}
function apply(data){
  if(data.type==='dark'){systemDark=data.dark===true;request();return;}
  if(data.type==='accessibility'){axOn=data.on===true;axSerial=0;axDoc=undefined;if(axOn)axTell();return;}
  if(data.type==='visit'){visit(data.address);return;}
  if(data.type==='resize'){({width,height,scale}=data);folded=Math.min(folded,foldRows());if(doc.graph)graphInput(1,width,height);scriptResize();request();}
  if(data.type==='scroll'){closeMenu();scrollBy(data.amount);}
  if(data.type==='swipe')swipe(data);
  // A long press (WebGesture hold, asked when the page's timer ran out) or a right click.
  if(data.type==='hold'&&gestures?.actions?.includes('hold')){
    const phase=call('',{op:'gesture',action:'hold',startX:data.startX,startY:data.startY,x:data.cssX,y:data.cssY,elapsed:data.elapsed}).phase;
    if(phase==='hold')menuPress(data,'hold');
  }
  if(data.type==='context')menuPress(data,'context');
  if(data.type==='menu')menuDone(data);
  if(data.type==='wheel')wheel(data);
  if(data.type==='command')command(data.command);
  // A touch pinch: the zoom at its start times the finger ratio, in steps of 5 percent,
  // from Lean's smallest (50) to Lean's largest text size on this screen (textZoom max;
  // 1000 with an engine without it). Lean lays the page out again at each new step; the
  // zoom at the end is kept, as the settings page's is.
  if(data.type==='pinch'){
    if(data.phase==='start'){pinchBase=percent;pinchMax=textZoom()?.max??1000;}
    else if(data.phase==='move'&&pinchBase&&Number.isFinite(data.ratio)){
      const next=Math.max(50,Math.min(pinchMax,Math.round(pinchBase*data.ratio/5)*5));
      if(next!==percent){percent=next;request();}
    }else if(data.phase==='end'){
      if(pinchBase&&pinchBase!==percent)zoomKept();
      pinchBase=undefined;
    }
  }
  if(data.type==='paste')command(14,data.text);
  if(data.type==='press'){
    const answer=call('',{op:'shellHit',shell:shell(),x:data.x,y:data.y,width,how:'tap',touch:data.pointer==='touch'});
    const control=answer.control;
    // A menu button acts when the tap lifts on it, in the page (menuDone).
    if(control&&menuControl(control))return;
    if(control){if(control!=='address')closeMenu();chrome(control);if(control==='address'&&answer.menu)openMenu();}
    else{if(focused)leaveAddress();if(doc.graph)graphInput(2,data.x,data.y);
      if(doc.script&&scriptPointers()){doc.script.pressed=true;scriptPointer('down',data.x,data.y,data.pointer);}}
  }
  if(data.type==='move'&&doc.graph&&!focused)graphInput(3,data.x,data.y);
  if(data.type==='move'&&doc.script?.pressed&&!focused)scriptPointer('move',data.x,data.y,data.pointer);
  if(data.type==='release'&&doc.graph){graphInput(4,data.x,data.y);return;}
  if(data.type==='release'&&doc.script?.pressed&&scriptPointers()){
    doc.script.pressed=false;
    // A press that scrolled the page is a pointercancel (Pointer Events 3 §4.1.3.5), so no click.
    if(data.scrolled)scriptPointer('cancel',data.x,data.y,data.pointer);
  }
  if(data.type==='release'&&frame&&!data.scrolled){
    if(call('',{op:'shellHit',shell:shell(),x:data.x,y:data.y,width}).control)return;
    if(scriptPointers()){if(doc.script)scriptPointer('up',data.x,data.y,data.pointer);}else scriptClick(data.x,data.y);
    // A click begins the SVG animations whose `begin` is a click on what it hits.
    if(doc.animation?.has&&current){const a=doc.animation;a.clicks=[...a.clicks,[Math.round(performance.now()-a.epoch),data.x,data.y-current.answer.layers.top+scroll]].slice(-16);a.running=true;request();}
    const target=hit(data.x,data.y);
    if(target?.href){const route=router.route({...site,href:target.href,base:doc.baseURL||doc.url,outside:doc?.outside??''});if(route)follow(route);}
  }
  if(data.type==='pageKey')pageKey(data);
  if(data.type==='text'&&focused){const {clipboard:_,...next}=call('',{op:'shellText',shell:shell(),text:data.text});field=next;request();}
  if(data.type==='key'&&focused){
    if(data.key===36)goTo(field.address);
    else if(data.key===53)leaveAddress();
    else{field=call('',{op:'shellKey',shell:shell(),key:data.key,modifiers:data.modifiers??0});request();}
  }
}
if(inWorker)self.onmessage=({data})=>receive(data);
/** Start the loop on this thread. Returns the function that takes input messages. */
export function onThisThread(deliver){post=message=>deliver({data:message});return receive;}
