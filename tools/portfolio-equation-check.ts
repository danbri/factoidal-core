// portfolio-equation-check.ts: the headless check of the portfolio page 09-equation.xml (issue
// https://github.com/danbri/factoidal-core/issues/1593). With the native engine LIB:
//   1. the engine runs the page's XSLT 4.0 stylesheet (xmlStylesheet, xslt: the calls of
//      prepareHTML), which calls the TOAN functions; the result must have one plot group and one
//      formula block for each combination of the constants, and the formulas must be MathML;
//   2. the page starts with its script on BubblePopJS; a probe script logs which plot group and
//      which formula block are shown, the points of the curve, and the value shown for `a`;
//   3. the test clicks the "+" button of the slider of `a` (the node that Lean's layout finds at the
//      button's centre, as a host finds a click target) and the probe logs again;
//   4. the page is drawn before and after the click (CPU raster).
// It passes when the shown group, the curve's points, the formula block and the value of `a`
// change as the stylesheet says (a: 1/2 to 1), the page script reports no error, and the two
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
const W=1000,H=2600;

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
const groups=[...html.matchAll(/<g id="plot-/g)].length,blocks=[...html.matchAll(/<div id="math-/g)].length;
check(groups===125&&blocks===125,`125 plot groups and 125 formula blocks (got ${groups} and ${blocks})`);
check(/<math xmlns="http:\/\/www.w3.org\/1998\/Math\/MathML"><mfrac><mn>1<\/mn><mn>2<\/mn><\/mfrac>|<mfrac><mn>1<\/mn><mn>2<\/mn><\/mfrac>/.test(html),
  "a formula shows the constant 1/2 as an mfrac");
check(html.includes("<b>34</b>"),"the exact sum for a = 1/2, b = -2, c = 1 (34) is on the page");

// 2. The page with a probe script, its scripts on BubblePopJS.
const PROBE=`<script>(function(){function state(t){var g=null,m=null;`+
  `document.querySelectorAll("g[id^=plot-]").forEach(function(e){if(e.getAttribute("display")==="inline")g=e;});`+
  `document.querySelectorAll("div[id^=math-]").forEach(function(e){if(!e.hidden)m=e;});`+
  `var b=document.getElementById("up-a").getBoundingClientRect(),r=document.getElementById("in-b").getBoundingClientRect();`+
  `console.log("probe "+JSON.stringify({t:t,plot:g&&g.id,points:g&&g.querySelectorAll("polyline")[1].getAttribute("points").slice(0,80),`+
  `math:m&&m.id,a:document.getElementById("out-a").textContent,button:[b.left+b.width/2,b.top+b.height/2],range:[r.left+r.width/2,r.top+r.height/2],`+
  `b:document.getElementById("in-b").value,focus:document.activeElement&&document.activeElement.id}));}`+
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
check(!!first&&first.plot==="plot-3-0-3"&&first.math==="math-3-0-3"&&first.a==="1/2",
  `the default combination is shown at load (got ${JSON.stringify(first)})`);

// 3. Click "+" of the slider of a, at the button's centre.
const late=probes().find(p=>p.t==="late");
const [bx,by]=late?.button??[0,0];
const {source:now,options:nowOptions}=page.request(W,H,{textScalePercent:100,zoomUnit:100});
const node=engine.nodeAt(now,W,H,{...nowOptions,url:pageURL,x:Math.round(bx),y:Math.round(by)});
check(typeof node==="number",`a node at the "+" button (${bx}, ${by})`);
if(typeof node==="number")take(call("",{action:"click",session:script.session,node}));
for(let i=0;i<2;i++)take(call("",{action:"advance",session:script.session,ms:16}));
const after=draw();
const second=probes().find(p=>p.t==="click");
check(!!second&&second.plot==="plot-4-0-3"&&second.math==="math-4-0-3"&&second.a==="1",
  `after the click a = 1 and its curve and formulas are shown (got ${JSON.stringify(second)})`);
check(!!second&&!!first&&second.points!==first.points,"the points of the shown curve change");
check(errors.length===0,`no page script error (${errors.slice(0,3).join(" | ")})`);

// Expected failure, https://github.com/danbri/factoidal-core/issues/1603: a click does not focus a
// range input, and ArrowRight does not step its value. When it starts to (b goes from 0 to 1), this check
// fails as a stale expected failure: then assert the step, the shown curve and the formulas.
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
const rangeStepped=!!keyed&&keyed.b!=="0";
check(!!keyed,"the key reached the page (keyup)");
check(!rangeStepped,"STALE expected failure (issue 1603): ArrowRight now steps a range input; change this check to assert the step");

// 4. The pictures differ inside the plot (the svg element: below the controls).
let differ=0;
for(let p=0;p<Math.min(before.length,after.length);p+=4)
  if(Math.abs(before[p]-after[p])+Math.abs(before[p+1]-after[p+1])+Math.abs(before[p+2]-after[p+2])>48)differ++;
check(differ>3000,`the pictures before and after the click differ (${differ} pixels)`);
try{engine.scriptSession("",{action:"close"});}catch{/* closed */}

const result={pass:failures.length===0,failures,expectedFailures:[{issue:1603,what:"ArrowRight on a focused range input",stepped:rangeStepped,probe:keyed}],xsltMs,htmlBytes:html.length,groups,blocks,first,second,differentPixels:differ,scriptErrors:errors};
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
