// host_parity_test.ts: the same pages through every host's path must give the same results
// (record: docs/designissues/2026-11-14-engine-integration.md, sections 7 and 8).
//
// The WPT score is measured by one host, the runner (tests/browser-wpt/testharness-run.ts). A page a
// person sees goes through another: the window (run_html.ts), Textnaut, or the Hub. Whatever only the
// runner does for a page is a pass the browser does not have. This check runs the fixtures of
// tests/browser-integration (original pages that use features together, as testharness.js tests)
// through each path and fails when
//
//   - a subtest fails that tests/browser-integration/expected.json does not list (`known`: fails in
//     every host today; `hosts.<path>`: fails or is missing in that host only, a known divergence);
//   - the tree a render replays (parse, then the session's commands) is not the tree the page's
//     scripts see, or a box of the render is not the box the scripts read (the prepared path);
//   - a block the window drew is not where the page's style sheet puts it (the window's shot);
//   - a host builds by hand a request that docs/web/hub/foafnaut/page-load.mjs makes for every host.
//
// A listed failure that passes is reported and does not fail the check: remove it from the list.
//
// Paths: `runner` (the runner's own page path, engineBackend), `prepared` (prepareHTML of the window
// and Textnaut, a session started and moved as run_html.ts does, one render), `window` (run_html.ts
// itself, off screen, with a shot), `textnaut` (textnaut.ts --dump). The Hub's worker runs in a
// browser only: it is checked here by its source, and in Chrome by the hub_*_check.mjs files.
//
// Needs the native engine library (WEB_RENDER_LIB, or .build/web-render/engines/libweb-render.dylib);
// the window path also needs .build/native/libnative-window.dylib and a GPU. Run:
//   deno test --no-check --allow-read --allow-write --allow-net --allow-run --allow-env --allow-ffi host_parity_test.ts
import {strict as assert} from "node:assert";

const lab=new URL(".",import.meta.url).pathname,root=new URL("../../../",import.meta.url).pathname;
const library=Deno.env.get("WEB_RENDER_LIB")??`${lab}.build/web-render/engines/libweb-render.dylib`;
const windowLibrary=`${lab}.build/native/libnative-window.dylib`;
const exists=(p:string)=>{try{return Deno.statSync(p).isFile;}catch{return false;}};
const fixtures=`${root}tests/browser-integration/`;
type Subtest={name:string;status:string;message?:string|null};
type Expected={fixtures:Record<string,{subtests:string[];known:Record<string,string>;hosts:Record<string,Record<string,string>>;
  painted:{name:string;rgb:number[];box:number[];area?:number;known?:string}[]}>};
const expected=JSON.parse(await Deno.readTextFile(`${fixtures}expected.json`)) as Expected;

// ---- the fixture server: the pages, WPT's testharness.js and this repository's report script ----
const types:Record<string,string>={html:"text/html; charset=utf-8",css:"text/css",js:"text/javascript",mjs:"text/javascript",
  json:"application/json",png:"image/png"};
function serve() {
  let port=0;
  const server=Deno.serve({hostname:"127.0.0.1",port:0,onListen:a=>{port=a.port;}},async request=>{
    const path=decodeURIComponent(new URL(request.url).pathname);
    const file=path==="/resources/testharnessreport.js"?`${root}tests/browser-wpt/testharnessreport.js`:
      path.startsWith("/resources/")?`${root}third_party/testing/wpt-scripting${path}`:
      path.startsWith("/integration/")&&!path.includes("..")?`${fixtures}pages/${path.slice(13)}`:undefined;
    if(!file)return new Response("not found",{status:404});
    try{return new Response(await Deno.readFile(file),{headers:{"content-type":types[file.split(".").pop()??""]??"application/octet-stream"}});}
    catch{return new Response("not found",{status:404});}
  });
  return {origin:()=>`http://127.0.0.1:${port}`,stop:()=>server.shutdown()};
}

// ---- the paths ---------------------------------------------------------------------------------
const deno=Deno.execPath(),base=["run","--no-check","--no-config","--no-npm","--node-modules-dir=none","-A","--unstable-ffi"];
async function run(args:string[],seconds:number,env:Record<string,string>={}) {
  const child=new Deno.Command(deno,{args,cwd:lab,env,stdout:"piped",stderr:"piped"}).spawn();
  const timer=setTimeout(()=>{try{child.kill("SIGKILL");}catch{/* ended */}},seconds*1000);
  const out=await child.output();clearTimeout(timer);
  return {code:out.code,stdout:new TextDecoder().decode(out.stdout),stderr:new TextDecoder().decode(out.stderr)};
}
const statusNames=["PASS","FAIL","TIMEOUT","NOTRUN","PRECONDITION_FAILED"];
/** The subtests in a host's page console lines (`page: __wpt_result {...}`). */
function resultsOf(text:string):Subtest[] {
  const out:Subtest[]=[];
  for(const line of text.split("\n")){
    const at=line.indexOf("__wpt_result ");if(at<0)continue;
    try{const r=JSON.parse(line.slice(at+13));out.push({name:r.name,status:statusNames[r.status]??String(r.status),message:r.message});}catch{/* a cut line */}
  }
  return out;
}
type Parity={harness:string;subtests:Subtest[];errors?:string[];rects?:Record<string,number[]>|null;dom?:string[][]|null;
  painted?:Record<string,number[]>;replayed?:string[][];commands?:number};
async function enginePath(which:"runner"|"prepared",url:string):Promise<Parity> {
  const r=await run([...base,"host_parity_paths.ts",which,url,"--native-engine",library],180);
  const line=r.stdout.split("\n").findLast(l=>l.startsWith("__parity "));
  assert(line,`${which}: no answer (exit ${r.code}): ${r.stderr.slice(-600)}`);
  return JSON.parse(line.slice(9));
}
async function windowPath(url:string,shot:string):Promise<{subtests:Subtest[];log:string}|undefined> {
  const r=await run([...base,"--unstable-webgpu","run_html.ts","--url",url,"--shot",shot,"--offscreen","--no-splash","--no-state",
    "--watch-sweep","7","--native-engine",library],120);
  // No GPU in this launch context (exit 2), or a window that never showed a frame (no display, a
  // missing part of the build): the path is not run, and the caller says so. A window that showed
  // the page and then failed is a failure.
  if(r.code===2||/GPU BLOCKED/.test(r.stderr)||(r.code!==0&&!r.stdout.includes('"native-html-presented"'))){
    console.log(`host parity: the window did not show the page (exit ${r.code}): ${r.stderr.trim().split("\n").slice(-2).join(" | ").slice(0,300)}`);
    return undefined;
  }
  assert.equal(r.code,0,`run_html.ts ended with ${r.code}: ${r.stderr.slice(-600)}`);
  return {subtests:resultsOf(r.stdout),log:r.stdout};
}
async function textnautPath(url:string):Promise<Subtest[]> {
  const r=await run(["run","--no-check","--no-prompt","-A","--import-map=textnaut/import_map.json","textnaut/textnaut.ts","--dump","--verbose","--width","100",url],
    120,{TEXTNAUT_NATIVE:library});
  return resultsOf(r.stderr);
}

// ---- a PNG's pixels (8-bit RGBA or RGB, not interlaced), for the window's shot --------------------
async function pngPixels(file:string):Promise<{width:number;height:number;rgba:Uint8Array}> {
  const bytes=await Deno.readFile(file),view=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength);
  let at=8,width=0,height=0,channels=4;const idat:Uint8Array[]=[];
  while(at<bytes.length){
    const length=view.getUint32(at),type=String.fromCharCode(...bytes.subarray(at+4,at+8)),data=bytes.subarray(at+8,at+8+length);
    if(type==="IHDR"){width=view.getUint32(at+8);height=view.getUint32(at+12);
      assert.equal(data[8],8,"PNG bit depth");channels=data[9]===6?4:data[9]===2?3:0;assert(channels,"PNG colour type");assert.equal(data[12],0,"PNG interlace");}
    else if(type==="IDAT")idat.push(data);
    at+=12+length;
  }
  const packed=new Blob(idat as BlobPart[]).stream().pipeThrough(new DecompressionStream("deflate"));
  const raw=new Uint8Array(await new Response(packed).arrayBuffer()),stride=width*channels,rgba=new Uint8Array(width*height*4);
  const line=new Uint8Array(stride),above=new Uint8Array(stride);
  for(let y=0;y<height;y++){
    const filter=raw[y*(stride+1)],row=raw.subarray(y*(stride+1)+1,(y+1)*(stride+1));
    for(let x=0;x<stride;x++){
      const a=x>=channels?line[x-channels]:0,b=above[x],c=x>=channels?above[x-channels]:0;
      const p=a+b-c,pa=Math.abs(p-a),pb=Math.abs(p-b),pc=Math.abs(p-c);
      const predicted=filter===0?0:filter===1?a:filter===2?b:filter===3?(a+b)>>1:(pa<=pb&&pa<=pc?a:pb<=pc?b:c);
      line[x]=(row[x]+predicted)&255;
    }
    for(let x=0;x<width;x++){
      rgba[(y*width+x)*4]=line[x*channels];rgba[(y*width+x)*4+1]=line[x*channels+1];rgba[(y*width+x)*4+2]=line[x*channels+2];
      rgba[(y*width+x)*4+3]=channels===4?line[x*channels+3]:255;
    }
    above.set(line);
  }
  return {width,height,rgba};
}
/** The box of the pixels of one colour (each channel within 6), in rows and columns that hold at
least 4 of them, and their count: [x, y, width, height, count], or undefined when there are none. */
function colourBox(image:{width:number;height:number;rgba:Uint8Array},rgb:number[],bgra=false) {
  const rows=new Uint32Array(image.height),columns=new Uint32Array(image.width);
  const [r,g,b]=bgra?[rgb[2],rgb[1],rgb[0]]:rgb;
  for(let y=0;y<image.height;y++)for(let x=0;x<image.width;x++){
    const i=(y*image.width+x)*4;
    if(Math.abs(image.rgba[i]-r)<=6&&Math.abs(image.rgba[i+1]-g)<=6&&Math.abs(image.rgba[i+2]-b)<=6){rows[y]++;columns[x]++;}
  }
  const first=(a:Uint32Array)=>a.findIndex(n=>n>=4),last=(a:Uint32Array)=>a.findLastIndex(n=>n>=4);
  if(first(rows)<0||first(columns)<0)return undefined;
  let count=0;for(let y=first(rows);y<=last(rows);y++)count+=rows[y];
  return [first(columns),first(rows),last(columns)-first(columns)+1,last(rows)-first(rows)+1,count];
}

// ---- the check ---------------------------------------------------------------------------------
/** The subtests of one path against the list: what failed that is not listed, and what is listed and passed. */
function judge(path:string,fixture:string,subtests:Subtest[]) {
  const want=expected.fixtures[fixture],listed={...want.known,...(want.hosts[path]??{})};
  const got=new Map(subtests.map(s=>[s.name,s]));
  const unexpected:string[]=[],nowPass:string[]=[];
  for(const name of want.subtests){
    const s=got.get(name),status=s?.status??"MISSING";
    if(status==="PASS"){if(name in listed)nowPass.push(name);}
    else if(!(name in listed))unexpected.push(`${name}: ${status}${s?.message?` (${s.message})`:""}`);
  }
  for(const s of subtests)if(!want.subtests.includes(s.name))unexpected.push(`${s.name}: a subtest that expected.json does not name`);
  if(nowPass.length)console.log(`host parity: ${path} ${fixture}: ${nowPass.length} listed failures pass now; remove them from expected.json:\n  ${nowPass.join("\n  ")}`);
  return unexpected;
}

const engine=exists(library);
if(!engine)console.log(`NOT RUN: host_parity_test.ts needs the native engine library (${library})`);

for(const fixture of Object.keys(expected.fixtures)) {
  Deno.test({name:`host parity: ${fixture} gives the listed results in the runner's path and the browser hosts' path`,ignore:!engine,
    sanitizeOps:false,sanitizeResources:false},async()=>{
    const server=serve();
    try{
      const url=`${server.origin()}/integration/${fixture}`;
      const runner=await enginePath("runner",url),prepared=await enginePath("prepared",url);
      const problems=[...judge("runner",fixture,runner.subtests).map(p=>`runner: ${p}`),...judge("prepared",fixture,prepared.subtests).map(p=>`prepared: ${p}`)];
      // The tree of the render (parse and replay of the commands) is the tree the scripts see.
      assert(prepared.dom&&prepared.replayed,"the prepared path gave no tree");
      assert.deepEqual(prepared.replayed,prepared.dom,"the tree a render replays differs from the tree the page's scripts see");
      // Each box the scripts read is the box of the render.
      for(const [id,rect] of Object.entries(prepared.rects??{})){
        const box=prepared.painted?.[id];
        if(!box){if(rect[2]*rect[3]>0)problems.push(`prepared: #${id} has the box [${rect}] for scripts and no box in the render`);continue;}
        if(box.some((v,i)=>Math.abs(v-rect[i])>0.02))problems.push(`prepared: #${id} is [${rect}] for scripts and [${box.map(v=>Math.round(v*100)/100)}] in the render`);
      }
      assert.deepEqual(problems,[]);
    }finally{await server.stop();}
  });
  Deno.test({name:`host parity: ${fixture} in Textnaut`,ignore:!engine,sanitizeOps:false,sanitizeResources:false},async()=>{
    const server=serve();
    try{assert.deepEqual(judge("textnaut",fixture,await textnautPath(`${server.origin()}/integration/${fixture}`)),[]);}
    finally{await server.stop();}
  });
  Deno.test({name:`host parity: ${fixture} in the window, with what it drew`,ignore:!engine||!exists(windowLibrary),sanitizeOps:false,sanitizeResources:false},async()=>{
    const server=serve(),shot=await Deno.makeTempFile({suffix:".png"});
    try{
      const shown=await windowPath(`${server.origin()}/integration/${fixture}`,shot);
      if(!shown){console.log("NOT RUN: host parity in the window needs the window to show a frame (a GPU)");return;}
      const problems=judge("window",fixture,shown.subtests);
      // What was drawn: each block of one colour, in CSS pixels from the header's corner.
      const image=await pngPixels(shot),want=expected.fixtures[fixture].painted;
      // The surface is BGRA or RGBA by platform: the header's colour says which.
      // The first entry is the plain strip at the top of the page: the others are measured from it.
      const header=want[0],bgra=!colourBox(image,header.rgb)&&!!colourBox(image,header.rgb,true);
      const origin=colourBox(image,header.rgb,bgra);
      if(!origin)problems.push(`window: nothing drawn in the colour of the top strip, rgb(${header.rgb})`);
      else {
        const scale=origin[2]/header.box[2];
        for(const block of want){
          const found=colourBox(image,block.rgb,bgra);
          const css=found?[(found[0]-origin[0])/scale,(found[1]-origin[1])/scale+header.box[1],found[2]/scale,found[3]/scale]:undefined;
          const ok=!!css&&css.every((v,i)=>Math.abs(v-block.box[i])<=1.5)&&(block.area===undefined||Math.abs(found![4]/(scale*scale)-block.area)<=block.area*0.04);
          const said=`${block.name}: drawn ${css?`[${css.map(v=>Math.round(v*10)/10)}]${block.area===undefined?"":` area ${Math.round(found![4]/(scale*scale))}`}`:"nowhere"}, the sheet says [${block.box}]${block.area===undefined?"":` area ${block.area}`}`;
          if(ok&&block.known)console.log(`host parity: window ${fixture}: listed as not drawn right, and it is now: ${block.name}; remove 'known' from expected.json`);
          if(!ok&&!block.known)problems.push(`window: ${said}`);
        }
      }
      assert.deepEqual(problems,[]);
    }finally{await server.stop();await Deno.remove(shot).catch(()=>{});}
  });
}

Deno.test({name:"host parity: anonymous control text paints and sizes the control without adding a DOM box",
  ignore:!engine},async()=>{
  const {loadHTML}=await import("./native_html_engine.ts");
  const native=await loadHTML(library);
  const source=`<!doctype html><style>body{margin:0;line-height:40px}</style>
    <input id="field" value="two words" style="vertical-align:top">
    <input id="short" type="submit" value="X">
    <input id="long" type="submit" value="Long label">
    <script>
      const r=document.getElementById("field").getBoundingClientRect();
      console.log(JSON.stringify([r.x,r.y,r.width,r.height]));
    </script>`;
  const width=800,height=600,url="https://example.test/form";
  const layout={url,liberal:true,textScalePercent:100,zoomUnit:100};
  try{
    const turn=native.scriptSession(source,{action:"start",engine:"bubblepop",url,width,height,layout});
    assert.deepEqual(turn.errors,[]);
    const frame=native.compile(source,width,height,{...layout,binary:false,checks:false});
    const facts=native.inspect(source,layout) as unknown as {nodes:{id:number;attributes:Record<string,string>}[]};
    const boxes=frame.webRender.boxes as number[][];
    const runs=frame.webRender.glyphRuns as {source:number;text:string}[];
    const node=(id:string)=>facts.nodes.find(n=>n.attributes?.id===id)!.id;
    const boxesOf=(id:string)=>boxes.filter(box=>box[0]===node(id)).map(box=>box.slice(1));
    const rect=JSON.parse(turn.logs[0]);
    assert.equal(rect[3],21,"the field has a 15 px content box, 2 px of padding and 4 px of border");
    assert.deepEqual(boxesOf("field"),[rect]);
    assert.deepEqual(runs.filter(run=>run.source===node("field")).map(run=>run.text),["two","words"]);
    assert(boxesOf("long")[0][2]>boxesOf("short")[0][2],"the button's label contributes to its intrinsic width");
  }finally{native.scriptSession("",{action:"close"});}
});

// A nested inline-block needs a border box even when it has no value to paint.
// The package has both engines. The same check also runs against a standalone Wasm build.
for(const backend of engine?["Wasm","native"]:["Wasm"]){
  Deno.test(`host parity: nested control border boxes and pointer hits in ${backend}`,async()=>{
    const {loadHTML}=await import("./native_html_engine.ts");
    const api=await loadHTML(backend==="native"?library:undefined);
    const source=`<!doctype html><style>body{margin:0}input{vertical-align:top}</style><span
      id="wrap" style="display:inline-block;padding:3px 7px"><input id="q" value="x"><input id="empty"></span>
      <span style="display:inline-block;width:200px"><input id="half" style="width:50%"></span>
      <script>
        for(const id of ["q","empty"]){
          const r=document.getElementById(id).getBoundingClientRect();
          const hit=document.elementFromPoint(r.x+3,r.y+3);
          console.log(JSON.stringify([id,[r.x,r.y,r.width,r.height],hit&&hit.id]));
        }
      </script>`;
    const width=800,height=600,url="https://example.test/nested-controls";
    const layout={url,liberal:true,textScalePercent:100,zoomUnit:100};
    try{
      const turn=api.scriptSession(source,{action:"start",engine:"bubblepop",url,width,height,layout});
      assert.deepEqual(turn.errors,[]);
      assert.equal(turn.logs.length,2);
      const frame=api.compile(source,width,height,{...layout,binary:false,checks:false});
      const facts=api.inspect(source,layout) as unknown as {nodes:{id:number;attributes:Record<string,string>}[]};
      const idOf=(name:string)=>facts.nodes.find(n=>n.attributes?.id===name)!.id;
      const boxes=frame.webRender.boxes as number[][];
      const boxesOf=(name:string)=>boxes.filter(b=>b[0]===idOf(name)).map(b=>b.slice(1));
      const [wrap]=boxesOf("wrap");
      assert(wrap,"the parent inline-block has a border box");
      const runs=frame.webRender.glyphRuns as {source:number;text:string}[];
      for(const [index,name] of ["q","empty"].entries()){
        const [id,rect,hit]=JSON.parse(turn.logs[index]);
        assert.equal(id,name);
        assert.deepEqual(boxesOf(name),[[wrap[0]+7+155*index,wrap[1]+3,155,21]]);
        assert.deepEqual(boxesOf(name),[rect]);
        assert.equal(hit,name);
        assert.deepEqual(runs.filter(run=>run.source===idOf(name)).map(run=>run.text),index===0?["x"]:[]);
      }
      assert.deepEqual(wrap.slice(2),[324,27],"the parent fits both fields and its padding");
      assert.deepEqual(boxesOf("half").map(r=>r[2]),[108],"half the parent content width plus padding and borders");
    }finally{api.scriptSession("",{action:"close"});}
  });
}

// ---- the hosts' sources: the shared steps are used, not written again -----------------------------
Deno.test("host parity: the hosts take their page steps from page-load.mjs",async()=>{
  const hub=await Deno.readTextFile(`${root}docs/web/hub/foafnaut/browser-worker.mjs`);
  const win=await Deno.readTextFile(`${lab}run_html.ts`);
  // The Hub fetches the linked sheets, and every request that lays the page out has the same fields.
  assert(/loadStyleSheets\(facts\.stylesheets,/.test(hub),"the Hub's prepare does not fetch the linked style sheets");
  for(const op of ["render","nodeAt","printLayout"]){
    const uses=hub.split("\n").filter(line=>line.includes(`op:'${op}'`)&&!line.includes("print-probe.html"));
    assert(uses.length>0,`the Hub makes no ${op} request`);
    for(const use of uses)assert(use.includes("pageLayoutFields(")||use.includes("printOptions()"),`a ${op} request of the Hub is built without pageLayoutFields: ${use.trim().slice(0,160)}`);
  }
  assert(/const layout=\{\.\.\.pageLayoutFields\(/.test(hub),"the Hub's script session layout is built without pageLayoutFields");
  assert(/return \{\.\.\.pageLayoutFields\(doc\),textScalePercent:printPercent\(\)/.test(hub),"the Hub's print request is built without pageLayoutFields");
  // A script fetch is answered with the server's type and X-Content-Type-Options, never with a made-up type.
  const text=await Deno.readTextFile(`${lab}textnaut/textnaut.ts`);
  // Textnaut gives a page its requests (module scripts, fetch), as the window does.
  assert(/network \? \{ network: true \}/.test(text)&&text.includes('action: "syncAnswer"')&&text.includes('action: "net"'),
    "Textnaut starts a session without page requests, or does not answer them");
  for(const [name,source] of [["the Hub",hub],["the window",win],["Textnaut",text]] as const){
    assert(source.includes("fetchedAnswer("),`${name} does not answer script fetches through fetchedAnswer`);
    assert(!/contentType:\s*["']["']/.test(source),`${name} answers a fetch with an empty Content-Type of its own`);
  }
});

// ---- page-load.mjs itself --------------------------------------------------------------------------
Deno.test("page-load: sheets, layout fields and script answers",async()=>{
  const {loadStyleSheets,pageLayoutFields,fetchedAnswer,rawOverFetch,MAX_SHEETS}=await import("../../../docs/web/hub/foafnaut/page-load.mjs");
  // Every listed sheet is fetched; one that is not read is a failure with its reason, not a silent gap.
  const listed=[{nodeId:4,url:"http://a.test/a.css"},{nodeId:7,url:"http://a.test/gone.css"},{nodeId:9,url:"http://b.test/b.css"}];
  const got=await loadStyleSheets(listed,(url:string)=>{
    if(url.endsWith("gone.css"))throw new Error("HTTP 404");
    return Promise.resolve({url:url+"?final",source:`/* ${url} */`});
  });
  assert.deepEqual(got.resources,[{nodeId:4,url:"http://a.test/a.css?final",source:"/* http://a.test/a.css */"},
    {nodeId:9,url:"http://b.test/b.css?final",source:"/* http://b.test/b.css */"}]);
  assert.deepEqual(got.resourceFailures,[{nodeId:7,url:"http://a.test/gone.css",reason:"HTTP 404"}]);
  // Past the engine's bound a sheet is a failure the engine hears of.
  const many=Array.from({length:MAX_SHEETS+2},(_,i)=>({nodeId:i,url:`http://a.test/${i}.css`}));
  const bounded=await loadStyleSheets(many,(url:string)=>Promise.resolve({url,source:""}));
  assert.equal(bounded.resources.length,MAX_SHEETS);assert.equal(bounded.resourceFailures.length,2);
  // The layout fields: the URL, the mode, and each list the host holds that is not empty.
  assert.deepEqual(pageLayoutFields({url:"http://a.test/",liberal:true,resources:got.resources,images:[],commands:[{op:"x"}],title:"not a layout field"}),
    {url:"http://a.test/",liberal:true,resources:got.resources,commands:[{op:"x"}]});
  assert.deepEqual(pageLayoutFields({url:"http://a.test/"}),{url:"http://a.test/"});
  // A script fetch: the status, type and nosniff header as sent; a throw is a network error.
  const response=(status:number,headers:Record<string,string>)=>(url:string)=>Promise.resolve(new Response("x()",{status,headers}) as Response&{url:string}).then(r=>Object.defineProperty(r,"url",{value:url}));
  assert.deepEqual(await fetchedAnswer({id:3,url:"http://a.test/w.js"},rawOverFetch(response(200,{"content-type":"text/plain","x-content-type-options":"nosniff"}))),
    {id:3,status:200,url:"http://a.test/w.js",contentType:"text/plain",contentTypeOptions:"nosniff",source:"x()"});
  assert.equal((await fetchedAnswer({id:4,url:"http://a.test/w.js"},rawOverFetch(response(404,{})))).status,404);
  assert.deepEqual(await fetchedAnswer({id:5,url:"http://a.test/w.js"},()=>Promise.reject(new Error("refused"))),
    {id:5,status:0,url:"http://a.test/w.js",contentType:"",contentTypeOptions:"",source:""});
});

// A subresource transfer: the engine's steps are followed as they are; the body the engine accepted is the answer.
Deno.test("page-load: a subresource transfer follows the engine's steps",async()=>{
  const {loadSubresource}=await import("../../../docs/web/hub/foafnaut/page-load.mjs");
  const asked:Record<string,unknown>[]=[],wires:Record<string,unknown>[]=[];
  // A stand-in for the op `subresource`: resolve, the request, a redirect, then done.
  const step=(request:Record<string,unknown>)=>{
    asked.push(request);
    const answer=request.answer as {status?:number}|undefined;
    if(request.action==="cancel")return {};
    if(request.action==="start")return {id:7,wire:{id:7,method:"",url:request.url,headers:[],resolve:true}};
    if(asked.length===2)return {id:7,wire:{id:7,method:"GET",url:"https://b.test/a.png",headers:[],address:"192.0.2.1",port:443}};
    if(answer?.status===302)return {id:7,wire:{id:7,method:"GET",url:"https://b.test/moved.png",headers:[],address:"192.0.2.2",port:443}};
    if(answer?.status===200)return {id:7,done:{status:200,type:"image/png",url:"https://b.test/moved.png",opaque:true}};
    return {id:7,fail:`status ${answer?.status}`};
  };
  const wire=(w:Record<string,unknown>)=>{
    wires.push(w);
    if(w.resolve)return Promise.resolve({id:7,addresses:["192.0.2.1"]});
    if(w.url==="https://b.test/a.png")return Promise.resolve({id:7,status:302,headers:[["location","/moved.png"]],bodyBase64:"bm8="});
    return Promise.resolve({id:7,status:200,headers:[["content-type","image/png"]],bodyBase64:"aGk="});
  };
  const got=await loadSubresource(step,wire,{url:"https://a.test/page",address:"198.51.100.4"},"image","https://b.test/a.png");
  assert.deepEqual(got,{url:"https://b.test/moved.png",status:200,contentType:"image/png",opaque:true,base64:"aGk="});
  // Each request the engine named was made, in order, unchanged; the engine never saw a body.
  assert.deepEqual(wires.map(w=>[w.resolve??false,w.url,w.address??""]),[[true,"https://b.test/a.png",""],[false,"https://b.test/a.png","192.0.2.1"],[false,"https://b.test/moved.png","192.0.2.2"]]);
  assert.deepEqual(asked[0],{action:"start",kind:"image",url:"https://b.test/a.png",documentURL:"https://a.test/page",referrerPolicy:"",crossorigin:"",address:"198.51.100.4"});
  assert.deepEqual(asked.slice(1).map(r=>[r.action,r.id]),[["answer",7],["answer",7],["answer",7]]);
  for(const request of asked)assert(!JSON.stringify(request).includes("bodyBase64"),"a body was sent to the engine's decision");
  // A data: URL is answered by the engine, with its body; nothing is sent.
  const before=wires.length;
  assert.deepEqual(await loadSubresource(()=>({id:1,done:{status:200,type:"image/png",url:"data:image/png;base64,aGk=",opaque:false,bodyBase64:"aGk="}}),wire,{url:"https://a.test/page"},"image","data:image/png;base64,aGk="),
    {url:"data:image/png;base64,aGk=",status:200,contentType:"image/png",opaque:false,base64:"aGk="});
  // A refusal is thrown with the engine's reason, and nothing is sent.
  await assert.rejects(()=>loadSubresource(()=>({id:2,fail:"refused by policy"}),wire,{url:"https://a.test/page"},"image","https://127.0.0.1/x"),/refused by policy/);
  assert.equal(wires.length,before);
  // The window uses the engine's steps for images, fonts, linked sheets and scripts.
  const doc=await Deno.readTextFile(`${lab}native_html_document.ts`);
  assert(doc.includes("loadSubresource(step,"),"the window does not follow the engine's subresource steps");
  for(const kind of ['"image"','"style"','"font"','"script"'])assert(doc.includes(`readSubresource(engine as SubresourceEngine,${kind},`)||doc.includes(`readSubresource(engine,${kind},`),`no ${kind} is read through readSubresource`);
});

Deno.test("classic-script subresource transport requires Lean admission before a network read",async()=>{
  const {readSubresource}=await import("./native_html_document.ts");
  const url="https://example.test/app.js",page="https://example.test/index.html";
  const requests:Record<string,unknown>[]=[];
  const reject={subresource:(request:Record<string,unknown>)=>{
    requests.push(request);
    return request.action==="cancel"?{}:{id:1,fail:"blocked script response type"};
  }};
  await assert.rejects(()=>readSubresource(reject,"script",url,page,1024),/blocked script response type/);
  assert.deepEqual(requests.map(r=>[r.action,r.kind]),[["cancel",undefined],["start","script"]]);
  const old={subresource:()=>{throw new Error("unknown document operation");}};
  let fallback=false;
  await assert.rejects(()=>readSubresource(old,"script",url,page,1024,undefined,()=>{
    fallback=true;
    return Promise.reject(new Error("unapproved transfer"));
  }),/No engine subresource route/);
  assert.equal(fallback,false);
});

// What scripts added: only what was not listed before is fetched; a link whose URL changed is new.
Deno.test("page-load: newly listed sheets and images",async()=>{
  const {newlyListed}=await import("../../../docs/web/hub/foafnaut/page-load.mjs");
  const listed={sheets:new Set<string>(),images:new Set<string>()};
  const first={stylesheets:[{nodeId:4,url:"http://a.test/a.css"}],images:[{key:"http://a.test/1.png",url:"http://a.test/1.png"}]};
  assert.deepEqual(newlyListed(listed,first),first);
  assert.deepEqual(newlyListed(listed,first),{stylesheets:[],images:[]});
  const later={stylesheets:[{nodeId:4,url:"http://a.test/a.css"},{nodeId:9,url:"http://a.test/b.css"},{nodeId:4,url:"http://a.test/c.css"}],
    images:[{key:"http://a.test/1.png",url:"http://a.test/1.png"},{key:"http://b.test/2.png",url:"http://b.test/2.png"}]};
  assert.deepEqual(newlyListed(listed,later),{stylesheets:[{nodeId:9,url:"http://a.test/b.css"},{nodeId:4,url:"http://a.test/c.css"}],
    images:[{key:"http://b.test/2.png",url:"http://b.test/2.png"}]});
  assert.deepEqual(newlyListed(listed,{}),{stylesheets:[],images:[]});
  // The window asks again after a turn that changed the tree.
  const doc=await Deno.readTextFile(`${lab}native_html_document.ts`),win=await Deno.readTextFile(`${lab}run_html.ts`);
  assert(doc.includes("newlyListed(listed,again)")&&win.includes("page.fetchAdded?.("),"the window does not fetch what script-made elements ask for");
});

// Animated values: from a turn to every layout request, and a frame only when they changed.
Deno.test("page-load: the animated values of a turn",async()=>{
  const {takeAnimated,pageLayoutFields}=await import("../../../docs/web/hub/foafnaut/page-load.mjs");
  const page:Record<string,unknown>={url:"http://a.test/"};
  // no field (no animation, or an engine from before it): nothing changes, no frame
  assert.equal(takeAnimated(page,{}),false);assert.equal(takeAnimated(page,{animated:[]}),false);
  assert.deepEqual(pageLayoutFields(page),{url:"http://a.test/"});
  const first=[[12,"opacity","0.25",false]];
  assert.equal(takeAnimated(page,{animated:first}),true);
  assert.deepEqual(pageLayoutFields(page),{url:"http://a.test/",animated:first});
  // the same list again costs no frame; a moved value does; the end of the animation removes the field
  assert.equal(takeAnimated(page,{animated:[[12,"opacity","0.25",false]]}),false);
  assert.equal(takeAnimated(page,{animated:[[12,"opacity","0.5",false]]}),true);
  assert.equal(takeAnimated(page,{}),false);
  assert.deepEqual(pageLayoutFields(page).animated,[[12,"opacity","0.5",false]]);
  assert.equal(takeAnimated(page,{animated:[]}),true);
  assert.deepEqual(pageLayoutFields(page),{url:"http://a.test/"});
  // every host takes it through the one function
  const doc=await Deno.readTextFile(`${lab}native_html_document.ts`),hub=await Deno.readTextFile(`${root}docs/web/hub/foafnaut/browser-worker.mjs`);
  assert(doc.includes("takeTurn(options,turn)")&&hub.includes("takeTurn(page,turn)"),"a host does not carry a turn's animated values to its requests");
});

// A script turn, the same rule in every host (issue 450): commands of a turn that changed the page
// and moved animated values ask for a frame; the Hub draws it on the layered path, as the window does.
Deno.test("page-load: a script turn on the page record",async()=>{
  const {takeTurn}=await import("../../../docs/web/hub/foafnaut/page-load.mjs");
  const page:Record<string,unknown>={};
  assert.equal(takeTurn(page,{changed:false}),false);
  const commands=[{op:"setAttribute",nodeId:3,name:"transform",value:"scale(2)"}];
  assert.equal(takeTurn(page,{changed:true,commands}),true);assert.deepEqual(page.commands,commands);
  assert.equal(takeTurn(page,{changed:false,animated:[[3,"opacity","0.5",false]]}),true);assert.deepEqual(page.commands,commands);
  assert.equal(takeTurn(page,{changed:false,animated:[[3,"opacity","0.5",false]]}),false);
  const hub=await Deno.readTextFile(`${root}docs/web/hub/foafnaut/browser-worker.mjs`);
  assert(/if\(takeTurn\(page,turn\)&&page===doc\)\{\s*bandWanted=layered!==false&&!!L;/.test(hub),"the Hub does not draw a script turn's frame on the layered path");
  // scripts first (page-load.mjs scriptsFirst), the rule of every host that starts a page in slices: the
  // turn's frame waits while the page's start has not finished, in the Hub and in the window
  const win=await Deno.readTextFile(`${lab}run_html.ts`);
  assert(/!first&&scriptsFirst\(\{now:performance\.now\(\),more:turn\.startMore===true,changedAt:changeHeld,layoutMs:lastLayoutMs\}\)/.test(hub)&&/sliceSteps:startSliceSteps/.test(hub),
    "the Hub does not start a page in slices with the scripts-first rule");
  assert(/scriptsFirst\(\{now,more:document\.script\?\.turn\.startMore===true,changedAt:pageChanged,layoutMs:lastLayoutMs\}\)/.test(win)&&/sliceSteps:startSliceSteps/.test(win),
    "the window does not start a page in slices with the scripts-first rule");
});

// @import: the engine names what it lacks, the host fetches, until nothing is lacking.
Deno.test("page-load: imported style sheets",async()=>{
  const {loadImports,pageLayoutFields}=await import("../../../docs/web/hub/foafnaut/page-load.mjs");
  // A stand-in for inspect: a.css is imported by the page, b.css by a.css, gone.css by b.css.
  const needs:Record<string,string[]>={"":["http://a.test/a.css"],"http://a.test/a.css":["http://a.test/b.css"],"http://a.test/b.css":["http://a.test/gone.css"]};
  const asked:string[][]=[];
  const inspect=(list:{url:string}[])=>{
    asked.push(list.map(s=>s.url));
    const have=new Set(list.map(s=>s.url));
    const lacking=["",...have].flatMap(u=>needs[u]??[]).filter(u=>!have.has(u));
    return lacking.length?{imports:lacking.map(url=>({url}))}:{};
  };
  const fetched:string[]=[],failed:string[]=[];
  const got=await loadImports(inspect,(url:string)=>{fetched.push(url);if(url.endsWith("gone.css"))throw new Error("HTTP 404");return Promise.resolve({url,source:`/* ${url} */`});},
    [],(url:string,reason:string)=>failed.push(`${url} ${reason}`));
  assert.deepEqual(got,[{url:"http://a.test/a.css",source:"/* http://a.test/a.css */"},{url:"http://a.test/b.css",source:"/* http://a.test/b.css */"}]);
  // each sheet is fetched once; the one that is not read is asked for once and reported
  assert.deepEqual(fetched,["http://a.test/a.css","http://a.test/b.css","http://a.test/gone.css"]);
  assert.deepEqual(failed,["http://a.test/gone.css HTTP 404"]);
  assert.deepEqual(asked,[[],["http://a.test/a.css"],["http://a.test/a.css","http://a.test/b.css"],["http://a.test/a.css","http://a.test/b.css"]]);
  // a page with no import: one question, nothing fetched
  let questions=0;
  assert.deepEqual(await loadImports(()=>{questions++;return {};},()=>{throw new Error("no fetch expected");}),[]);
  assert.equal(questions,1);
  assert.deepEqual(pageLayoutFields({url:"http://a.test/",imported:got}).imported,got);
  const doc=await Deno.readTextFile(`${lab}native_html_document.ts`),hub=await Deno.readTextFile(`${root}docs/web/hub/foafnaut/browser-worker.mjs`);
  assert(doc.includes("loadImports(")&&hub.includes("loadImports("),"a host does not fetch imported style sheets through loadImports");
});
// A window shows a page before its images are in: prepareHTML answers with no image waited
// for, the engine is given them only when the host says the page is shown, and the page's
// revision grows when they are in (the host draws again). The default waits, as before.
Deno.test("page-load: a window takes a page's images after its first frame",async()=>{
  const {prepareHTML,setImagesAfterFirstFrame}=await import("./native_html_document.ts");
  const dir=await Deno.makeTempDir();
  try{
    await Deno.writeTextFile(`${dir}/p.html`,"<p>x</p><img src=a.png alt=a>");
    await Deno.writeFile(`${dir}/a.png`,new Uint8Array([137,80,78,71,13,10,26,10]));
    const loads:string[]=[];
    const engine={
      xmlStylesheet:()=>({}),xslt:()=>({source:""}),
      inspect:(_s:string,o:Record<string,unknown>)=>({scripts:[],stylesheets:[],images:[{key:"a.png",url:new URL("a.png",o.url as string).href}],
        baseURL:o.url,title:"t",icon:null}),
      imageInfo:()=>({held:0}),imageLoad:(_b:Uint8Array,key:string)=>{loads.push(key);},
      compile:()=>({}),selectedText:()=>"",findInPage:()=>({}),
    };
    const options=(page:{request:(w:number,h:number)=>{options:unknown}})=>page.request(100,100).options as Record<string,unknown>;
    // the default: the images are in the first request
    const waited=await prepareHTML(engine as never,`file://${dir}/p.html`,undefined,undefined,{liberal:true}) as never as
      {request:(w:number,h:number)=>{options:unknown};revision:()=>number;imagesPending:()=>boolean;startImages:()=>void};
    assert.deepEqual(loads,["a.png"]);
    assert.equal(waited.imagesPending(),false);
    assert.equal((options(waited).heldImages as unknown[]).length,1);
    // a window: none in the first request, none given to the engine until the page is shown
    setImagesAfterFirstFrame(true);loads.length=0;
    const shown=await prepareHTML(engine as never,`file://${dir}/p.html`,undefined,undefined,{liberal:true}) as typeof waited;
    assert.deepEqual(loads,[]);
    assert.equal(shown.imagesPending(),true);
    assert.equal(options(shown).heldImages,undefined);
    const before=shown.revision();
    shown.startImages();shown.startImages();
    for(let i=0;i<200&&shown.imagesPending();i++)await new Promise(done=>setTimeout(done,5));
    assert.deepEqual(loads,["a.png"]);
    assert.equal(shown.imagesPending(),false);
    assert.equal(shown.revision(),before+1);
    assert.equal((options(shown).heldImages as unknown[]).length,1);
  }finally{setImagesAfterFirstFrame(false);await Deno.remove(dir,{recursive:true});}
});
// The loader reads sheets and scripts several at a time and keeps the document's order.
Deno.test("page-load: work in order, a few at a time",async()=>{
  const {inOrder}=await import("./native_html_document.ts");
  let running=0,most=0;
  const got=await inOrder([5,1,4,2,3,0],3,async(ms:number,index:number)=>{
    running++;most=Math.max(most,running);
    await new Promise(done=>setTimeout(done,ms*3));
    running--;return `${index}:${ms}`;
  });
  assert.deepEqual(got,["0:5","1:1","2:4","3:2","4:3","5:0"]);
  assert.equal(most,3);
  assert.deepEqual(await inOrder([],6,async()=>1),[]);
  // a failure is thrown after the work that had started has ended, and no more is started
  let started=0,ended=0;
  await assert.rejects(inOrder([1,2,3,4,5,6,7,8],2,async(n:number)=>{
    started++;await new Promise(done=>setTimeout(done,2));ended++;
    if(n===2)throw new Error("two");return n;
  }),/two/);
  assert.equal(started,ended);
  assert(started<8,"work was started after a failure");
});
