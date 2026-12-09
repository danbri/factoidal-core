// portfolio-equation-check.ts: the headless check of the portfolio page 09-equation.xml (issue
// https://github.com/danbri/factoidal-core/issues/1593). With the native engine LIB:
//   1. the engine runs the page's XSLT 4.0 stylesheet (xmlStylesheet, xslt: the calls of
//      prepareHTML), which calls the TOAN functions; the result must have one drawing for each
//      combination of the constants (75), formulas as MathML with a fraction, a square root and a
//      sum, the units of the energy, and the refusal of the units check;
//   2. the page starts with its script on BubblePopJS; a probe script logs which drawing is shown,
//      the points of the ball's path, and the value shown for v0;
//   3. the test clicks the "+" button of the slider of v0 (the node that Lean's layout finds at the
//      button's centre, as a host finds a click target) and the probe logs again;
//   4. the page is drawn before and after the click (CPU raster).
// It passes when the shown drawing, the path's points and the value of v0 change as the
// stylesheet says (v0: 6 to 8), the page script reports no error, and the two
// pictures differ inside the plot.
//
//   deno run -A --unstable-ffi tools/portfolio-equation-check.ts --native-engine LIB [--out DIR]
//
// Exit 0 when the check passes. DIR (optional) receives before.png, after.png and result.json.
import {loadHTML,nativeBackends,unpackAnswer} from "../labs/demos/foafnaut/native_html_engine.ts";
import {loadFontFile,prepareHTML,readSource,setScriptHost} from "../labs/demos/foafnaut/native_html_document.ts";
import {pngOf} from "../labs/demos/foafnaut/png_write.ts";

const args=Deno.args,opt=(n:string,d="")=>{const i=args.indexOf(n);return i<0?d:args[i+1];};
const library=opt("--native-engine"),outDir=opt("--out");
if(!library){console.error("--native-engine LIB [--out DIR]");Deno.exit(2);}
const xmlPath=new URL("../labs/demos/foafnaut/pages/portfolio/09-equation.xml",import.meta.url);
const fontFile=decodeURIComponent(new URL("../third_party/fonts/noto-sans/NotoSans-Regular.ttf",import.meta.url).pathname);
const W=1000,H=4000;

type Turn=import("../labs/demos/foafnaut/native_html_engine.ts").ScriptTurn&{logs:string[];errors:string[]};
const failures:string[]=[];
const check=(ok:boolean,what:string)=>{if(!ok)failures.push(what);};

const engine=await loadHTML(library);
const bytesBackend=nativeBackends(library).bytes;
await loadFontFile(engine,fontFile,"Noto Sans","bytes");

// 1. The stylesheet, run by the engine.
const url=xmlPath.href;
const xmlSource=await Deno.readTextFile(xmlPath);
const xml=await engine.xmlStylesheet(xmlSource,{url}) as {url?:string};
check(!!xml.url,"the XML page names a stylesheet");
const sheet=await readSource(xml.url!);
const t0=performance.now();
const made=await engine.xslt(xmlSource,{url,stylesheet:sheet.source,stylesheetURL:sheet.url}) as {source:string;syntax?:string};
const xsltMs=Math.round(performance.now()-t0);
const html=made.source;
const groups=[...html.matchAll(/<g id="plot-/g)].length;
check(groups===75,`75 drawings (got ${groups})`);
for(const [what,text] of [["a fraction","<mfrac>"],["a square root","<msqrt>"],["a sum with bounds","<munderover>"],
  ["the units of the energy","m² kg s⁻²"],["the refusal of the units check","Refused by the units check"]])
  check(html.includes(text),`the page has ${what} (${text})`);

// 2. The page with a probe script, its scripts on BubblePopJS.
const PROBE=`<script>(function(){function state(t){var g=null;`+
  `document.querySelectorAll("g[id^=plot-]").forEach(function(e){if(e.getAttribute("display")==="inline")g=e;});`+
  `var b=document.getElementById("up-v0").getBoundingClientRect(),r=document.getElementById("in-h0").getBoundingClientRect();`+
  `console.log("probe "+JSON.stringify({t:t,plot:g&&g.id,points:g&&g.querySelector("polyline").getAttribute("points").slice(0,80),`+
  `v0:document.getElementById("out-v0").textContent,button:[b.left+b.width/2,b.top+b.height/2],range:[r.left+r.width/2,r.top+r.height/2],`+
  `b:document.getElementById("in-h0").value,focus:document.activeElement&&document.activeElement.id}));}`+
  `state("load");setTimeout(function(){state("late");},40);document.addEventListener("click",function(){state("click");});`+
  `document.addEventListener("keyup",function(){state("key");});})();</script>`;
const source=html.replace(/<\/body\s*>/i,PROBE+"</body>");
const pageURL=new URL("09-equation.html",xmlPath).href;
const call=(src:string,request:Record<string,unknown>)=>engine.scriptSession(src,request) as unknown as Turn;
setScriptHost({start:async(src,u,resources,encoding,mode={})=>call(src,{action:"start",url:u,resources,width:W,height:H,zoomUnit:100,
  layout:{url:u,textScalePercent:100,zoomUnit:100,...mode},engine:"bubblepop",...(encoding?{encoding}:{})})});
const page=await prepareHTML(engine,pageURL,undefined,source,{liberal:true});
const script=page.script;
if(!script){console.log(JSON.stringify({pass:false,error:"no script session"}));Deno.exit(1);}
const logs:string[]=[],errors:string[]=[];
const take=(t:Turn)=>{for(const l of t.logs??[])logs.push(String(l));for(const e of t.errors??[])errors.push(String(e).slice(0,300));page.applyTurn(t as never);};
take(script.turn as unknown as Turn);
for(let i=0;i<8;i++){take(call("",{action:"advance",session:script.session,ms:16}));
  const layout=page.takeLayoutChange();if(layout)take(call("",{action:"advance",session:script.session,ms:0,layout}));}
const probes=()=>logs.filter(l=>l.startsWith("probe ")).map(l=>JSON.parse(l.slice(6)));

function draw():Uint8Array{
  const {source:s,options}=page.request(W,H,{textScalePercent:100,zoomUnit:100});
  const buffer=bytesBackend(s,JSON.stringify({...options,op:"render",checks:false,cpu:true,partialNote:false}),W,H);
  const {head,sections}=unpackAnswer(buffer);
  if((head as {error?:string}).error)throw new Error(String((head as {error?:string}).error));
  const scene=(head.page??head) as Record<string,unknown>;
  const [offset,length]=sections[scene.pixelsSection as number];
  return new Uint8Array(buffer,offset,length).slice();
}
const before=draw();
const first=probes()[0];
check(!!first&&first.plot==="plot-2-2-0"&&first.v0==="6",
  `the default combination is shown at load (got ${JSON.stringify(first)})`);

// 3. Click "+" of the slider of v0, at the button's centre.
const late=probes().find(p=>p.t==="late");
const [bx,by]=late?.button??[0,0];
const {source:now,options:nowOptions}=page.request(W,H,{textScalePercent:100,zoomUnit:100});
const node=engine.nodeAt(now,W,H,{...nowOptions,url:pageURL,x:Math.round(bx),y:Math.round(by)});
check(typeof node==="number",`a node at the "+" button (${bx}, ${by})`);
if(typeof node==="number")take(call("",{action:"click",session:script.session,node}));
for(let i=0;i<2;i++)take(call("",{action:"advance",session:script.session,ms:16}));
const after=draw();
const second=probes().find(p=>p.t==="click");
check(!!second&&second.plot==="plot-3-2-0"&&second.v0==="8",
  `after the click v0 = 8 and its drawing is shown (got ${JSON.stringify(second)})`);
check(!!second&&!!first&&second.points!==first.points,"the points of the ball's path change");
check(errors.length===0,`no page script error (${errors.slice(0,3).join(" | ")})`);

// Expected failure, https://github.com/danbri/factoidal-core/issues/1603: a click does not focus a
// range input, and ArrowRight does not step its value. When it starts to (the input of h0 goes from 2 to 3),
// this check fails as a stale expected failure: then assert the step and the shown drawing.
const [rx,ry]=late?.range??[0,0];
const {source:now2,options:nowOptions2}=page.request(W,H,{textScalePercent:100,zoomUnit:100});
const rangeNode=engine.nodeAt(now2,W,H,{...nowOptions2,url:pageURL,x:Math.round(rx),y:Math.round(ry)});
let keyed:Record<string,unknown>|undefined;
if(typeof rangeNode==="number"){
  take(call("",{action:"click",session:script.session,node:rangeNode}));
  take(call("",{action:"key",session:script.session,key:"ArrowRight"}));
  for(let i=0;i<2;i++)take(call("",{action:"advance",session:script.session,ms:16}));
  keyed=probes().find(p=>p.t==="key");
}
const rangeStepped=!!keyed&&keyed.b!=="2";
check(!!keyed,"the key reached the page (keyup)");
check(!rangeStepped,"STALE expected failure (issue 1603): ArrowRight now steps a range input; change this check to assert the step");

// 4. The pictures differ inside the plot (the svg element: below the controls).
let differ=0;
for(let p=0;p<Math.min(before.length,after.length);p+=4)
  if(Math.abs(before[p]-after[p])+Math.abs(before[p+1]-after[p+1])+Math.abs(before[p+2]-after[p+2])>48)differ++;
check(differ>3000,`the pictures before and after the click differ (${differ} pixels)`);
try{engine.scriptSession("",{action:"close"});}catch{/* closed */}

const result={pass:failures.length===0,failures,expectedFailures:[{issue:1603,what:"ArrowRight on a focused range input",stepped:rangeStepped,probe:keyed}],xsltMs,htmlBytes:html.length,groups,first,second,differentPixels:differ,scriptErrors:errors};
if(outDir){
  await Deno.mkdir(outDir,{recursive:true});
  const opaque=(rgba:Uint8Array)=>{const o=new Uint8Array(rgba.length);for(let p=0;p<rgba.length;p+=4){const a=rgba[p+3];
    for(let c=0;c<3;c++)o[p+c]=a===255?rgba[p+c]:Math.round((rgba[p+c]*a+255*(255-a))/255);o[p+3]=255;}return o;};
  await Deno.writeFile(`${outDir}/before.png`,await pngOf(W,H,opaque(before)));
  await Deno.writeFile(`${outDir}/after.png`,await pngOf(W,H,opaque(after)));
  await Deno.writeTextFile(`${outDir}/result.json`,JSON.stringify(result,null,1));
}
console.log(JSON.stringify(result));
Deno.exit(result.pass?0:1);
