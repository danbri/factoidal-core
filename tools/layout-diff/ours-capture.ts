// ours-capture.ts: the Foafnaut producer of a capture for tools/layout-diff.py (CAPTURE.md).
// It draws one page, in each variant, with the native engine as tests/browser-wpt/reftest-render.ts
// does (prepareHTML with its sheets, images and web fonts; scripts on BubblePopJS; the CPU raster;
// Noto Sans with the Hub's fallback fonts, Liberation Serif and Liberation Mono), and gets the
// element boxes from tools/layout-diff/boxes.js run as the page's last script on BubblePopJS, so
// that the boxes are what a page script reads (getBoundingClientRect), as in the other renderers.
//
//   REALPAGES_REPLAY=SNAPSHOT.zip deno run -A --unstable-ffi \
//     --preload labs/demos/foafnaut/realpages/replay.ts tools/layout-diff/ours-capture.ts \
//     --native-engine LIB --page ID --url URL --variants JSON --out CAPTURE_DIR
//
// (replay.ts answers every http(s) request from the snapshot; a file: page needs no replay.)
// Variant: {name,width,height,scale,text} with width and height in CSS px. The engine is asked as
// a window of width*scale x height*scale device px with zoomUnit = scale*100 and
// textScalePercent = text*scale (WebDocument.lean, "Device pixels": text zoom is device px of
// text for each CSS px). The picture is the first screen, device px. A mobile variant sends
// viewportMeta:true: the page is laid out at the width of its viewport meta element (980 CSS px
// with none), as Mobile Safari does (WebDocument.viewportRequest).
import {loadHTML,nativeBackends,unpackAnswer} from "../../labs/demos/foafnaut/native_html_engine.ts";
import {inputURL,loadFontFile,prepareHTML,readSource,setFontHost,setScriptHost,setImagesAfterFirstFrame} from "../../labs/demos/foafnaut/native_html_document.ts";
import {fallbackFontHost,loadFallbackFonts} from "../../labs/demos/foafnaut/native_html_fonts.ts";
import {MONO_FAMILY,SERIF_FAMILY,monoFontPath,serifFontPath} from "../../labs/demos/foafnaut/serif_font.ts";
import {netAnswer} from "../../labs/demos/foafnaut/native_net.ts";
import {pngOf} from "../../labs/demos/foafnaut/png_write.ts";
// @ts-ignore plain JavaScript module of the Hub
import {fetchedAnswer} from "../../docs/web/hub/foafnaut/page-load.mjs";

const args=Deno.args,opt=(n:string,d="")=>{const i=args.indexOf(n);return i<0?d:args[i+1];};
const library=opt("--native-engine"),pageId=opt("--page"),pageURL=opt("--url"),outDir=opt("--out");
if(!library||!pageId||!pageURL||!outDir){console.error("--native-engine LIB --page ID --url URL --variants JSON --out DIR");Deno.exit(2);}
type Variant={name:string;width:number;height:number;scale:number;text?:number;mobile?:boolean};
const variants=JSON.parse(opt("--variants","[]")) as Variant[];
const advanceSteps=Number(opt("--steps","3000"));
const fontFile=decodeURIComponent(new URL("../../third_party/fonts/noto-sans/NotoSans-Regular.ttf",import.meta.url).pathname);
const BOXES=await Deno.readTextFile(new URL("./boxes.js",import.meta.url));
// The page's last script: after the load and two frames, the boxes on the console in pieces of
// 3,000 characters (a console line may be cut).
const MARK="__layoutdiff";
const CHUNK=Number(opt("--chunk","150"));
const boxesScript=`<script>(function(){var s=document.currentScript;if(s&&s.parentNode)s.parentNode.removeChild(s);`+
  `function report(t){var n=Math.ceil(t.length/3000);for(var i=0;i<n;i++)console.log("${MARK} "+i+"/"+n+" "+t.slice(i*3000,(i+1)*3000));}`+
  `function go(){requestAnimationFrame(function(){requestAnimationFrame(function(){`+
  `window.__layoutDiffChunk=${CHUNK};window.__layoutDiffDone=report;`+
  `try{${BOXES.replace(/\/\/[^\n]*\n/g,"\n").replace(/<\/script/gi,"<\\/script").trim()};}catch(e){report(JSON.stringify({error:String(e)}));}`+
  `});});}`+
  `if(document.readyState==="complete")go();else addEventListener("load",go);})();</script>`;

type Turn=import("../../labs/demos/foafnaut/native_html_engine.ts").ScriptTurn&{netSync?:unknown;netRequests?:unknown[];fetches?:{id:number;url:string}[];logs:string[];errors:string[]};
const engine=await loadHTML(library);
const bytesBackend=nativeBackends(library).bytes;
await loadFontFile(engine,fontFile,"Noto Sans","bytes");
const fallbacks=fallbackFontHost(fonts=>loadFallbackFonts(engine,fonts),source=>engine.bundledFonts(source,{fallbackOnly:true}));
setFontHost(async(source:string)=>{await fallbacks.page(source);});
setImagesAfterFirstFrame(false);
const faces={serif:false,mono:false};
let win={width:390,height:844,unit:100,text:100,mobile:false};
const call=(source:string,request:Record<string,unknown>)=>engine.scriptSession(source,request) as unknown as Turn;
const synced=async(turn:Turn):Promise<Turn>=>{
  for(let i=0;turn.netSync&&i<4096;i++)turn=call("",{action:"syncAnswer",session:turn.session,answer:await netAnswer(turn.netSync as never)});
  return turn;
};
// --no-scripts: no script host, so the engine draws the page with its scripts not run (and there
// are no boxes: they come from a page script).
const noScripts=args.includes("--no-scripts");
if(!noScripts)setScriptHost({start:async(source,url,resources,encoding,mode={})=>synced(call(source,{action:"start",url,resources,
  width:win.width,height:win.height,zoomUnit:win.unit,layout:{url,textScalePercent:win.text,zoomUnit:win.unit,...(win.mobile?{viewportMeta:true}:{}),...mode},engine:"bubblepop",
  ...(encoding?{encoding}:{}),network:true}))});

function withBoxes(source:string):string {
  const at=source.search(/<\/body\s*>/i);
  return at<0?source+boxesScript:source.slice(0,at)+boxesScript+source.slice(at);
}

async function draw(v:Variant) {
  const unit=Math.round(v.scale*100),text=Math.round((v.text??100)*v.scale);
  const W=Math.round(v.width*v.scale),H=Math.round(v.height*v.scale);
  win={width:W,height:H,unit,text,mobile:!!v.mobile};
  const decode=(b:Uint8Array,c:string)=>(engine as {decodeDocument?:(b:Uint8Array,c:string)=>{encoding:string;source:string}|undefined}).decodeDocument?.(b,c);
  const read=await readSource(inputURL(pageURL,!/^(https?|file):/.test(pageURL)),undefined,decode);
  const page=await prepareHTML(engine,read.url,undefined,withBoxes(read.source),{liberal:true});
  const logs:string[]=[],errors:string[]=[];
  const script=page.script;
  if(script){
    const take=async(next:Turn)=>{
      for(const l of next.logs??[])logs.push(String(l));
      for(const e of next.errors??[])if(errors.length<6)errors.push(String(e).slice(0,200));
      page.applyTurn(next as never);
      for(const wire of next.netRequests??[])await take(await synced(call("",{action:"net",session:next.session,results:[await netAnswer(wire as never)]})));
      if(next.fetches?.length){
        const results=await Promise.all(next.fetches.map(f=>fetchedAnswer(f,async(target:string)=>{
          const r=await readSource(target);
          return {status:200,url:r.url,contentType:r.contentType,contentTypeOptions:r.contentTypeOptions,source:r.source};})));
        await take(await synced(call("",{action:"fetched",session:next.session,results})));
      }
    };
    await take(script.turn as unknown as Turn);
    for(let i=0;i<advanceSteps&&!logs.some(l=>l.includes(MARK));i++){
      await take(await synced(call("",{action:"advance",session:script.session,ms:16})));
      const layout=page.takeLayoutChange();if(layout)await take(await synced(call("",{action:"advance",session:script.session,ms:0,layout})));
    }
    // two more frames after the boxes, as the page is drawn after them
    for(let i=0;i<2;i++)await take(await synced(call("",{action:"advance",session:script.session,ms:16})));
  }
  const {source,options}=page.request(W,H,{textScalePercent:text,zoomUnit:unit});
  const request=JSON.stringify({...options,...(v.mobile?{viewportMeta:true}:{}),op:"render",checks:false,cpu:true,partialNote:false});
  let buffer=bytesBackend(source,request,W,H);
  const wants=unpackAnswer(buffer).head as {wantsSerif?:unknown;wantsMono?:unknown};
  let again=false;
  if(wants.wantsSerif===true&&!faces.serif){faces.serif=true;again=true;await loadFontFile(engine,serifFontPath(),SERIF_FAMILY,"bytes","serif");}
  if(wants.wantsMono===true&&!faces.mono){faces.mono=true;again=true;await loadFontFile(engine,monoFontPath(),MONO_FAMILY,"bytes","mono");}
  if(again)buffer=bytesBackend(source,request,W,H);
  if(script)try{engine.scriptSession("",{action:"close"});}catch{/* closed */}
  const {head,sections}=unpackAnswer(buffer);
  if((head as {error?:string}).error)throw new Error(String((head as {error?:string}).error));
  const scene=(head.page??head) as Record<string,unknown>;
  const k=scene.pixelsSection;
  if(typeof k!=="number")throw new Error("render answer has no CPU pixels");
  const [offset,length]=sections[k];
  const rgba=new Uint8Array(buffer,offset,length),out=new Uint8Array(length);
  for(let p=0;p<length;p+=4){const a=rgba[p+3];
    for(let c=0;c<3;c++)out[p+c]=a===255?rgba[p+c]:Math.round((rgba[p+c]*a+255*(255-a))/255);out[p+3]=255;}
  const dir=`${outDir}/${pageId}/${v.name}`;
  await Deno.mkdir(dir,{recursive:true});
  await Deno.writeFile(`${dir}/screenshot.png`,await pngOf(W,H,out));
  // the boxes: the pieces of the last complete set on the console
  const parts=new Map<number,string>();let count=0;
  for(const l of logs){const m=l.match(new RegExp(`${MARK} (\\d+)/(\\d+) ([\\s\\S]*)$`));if(m){count=Number(m[2]);parts.set(Number(m[1]),m[3]);}}
  let boxes:Record<string,unknown>={elements:[],error:script?"the box script gave no answer":"no script session"};
  if(count&&parts.size===count){try{boxes=JSON.parse([...Array(count).keys()].map(i=>parts.get(i)).join(""));}catch(e){boxes={elements:[],error:`boxes JSON: ${e}`};}}
  const diags=((scene.diagnostics??head.diagnostics) as {feature?:string;message?:string}[]|undefined)??[];
  const skipped=[...new Set(diags.map(d=>`${d.feature??""}: ${d.message??""}`.slice(0,160)))].slice(0,20);
  await Deno.writeTextFile(`${dir}/boxes.json`,JSON.stringify({renderer:`foafnaut ${library.split("/").pop()}`,page:pageId,url:pageURL,variant:v.name,
    viewport:{width:v.width,height:v.height},scale:v.scale,text:v.text??100,textMethod:`textScalePercent ${text} at zoomUnit ${unit}`,
    scriptErrors:errors,skipped,...boxes}));
  return {elements:(boxes.elements as unknown[]).length,errors:errors.length,...(boxes.error?{boxError:boxes.error}:{})};
}

let failed=0;
for(const v of variants){
  const t=performance.now();
  try{const r=await draw(v);console.log(JSON.stringify({page:pageId,variant:v.name,ms:Math.round(performance.now()-t),...r}));}
  catch(e){failed++;try{engine.scriptSession("",{action:"close"});}catch{/* none */}
    console.log(JSON.stringify({page:pageId,variant:v.name,ms:Math.round(performance.now()-t),error:String(e instanceof Error?e.message:e).slice(0,400)}));}
}
Deno.exit(failed?1:0);
