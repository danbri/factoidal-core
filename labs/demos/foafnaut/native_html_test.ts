// Real published Lean module + file/HTTP inputs. GPU/window qualification is a
// separate desktop check; these tests never create a native window or adapter.
import {strict as assert} from "node:assert";
import {pathToFileURL} from "node:url";
import {loadHTML} from "./native_html_engine.ts";
import {inputURL,loadFontFile,navigationURL,prepareHTML,readSource,type DocumentCookies} from "./native_html_document.ts";
import {requestRenderPlan} from "./render_plan.ts";
import {startCompileWorker} from "./native_html_compile.ts";
import {READBACK_COMMANDS} from "./native_html_session.ts";

let engine=await loadHTML();
const html=(body:string,css="")=>`<!doctype html><style>body{margin:0;font-family:monospace;font-size:14px;line-height:20px}${css}</style>${body}`;
const facts={maxUniformBufferBindingSize:65536,maxStorageBufferBindingSize:134217728,maxTextureDimension2D:4096,maxBufferSize:268435456};

Deno.test("published Lean default file reflows and picks its own link",async()=>{
  const document=await prepareHTML(engine,new URL("./native-html/default.html",import.meta.url).href);
  const wide=document.compile(1280,800),narrow=document.compile(480,800);
  assert.equal(wide.abi,"lean-svg-v1");assert(wide.data.length>0);
  assert.notDeepEqual(wide.webRender.links,narrow.webRender.links);
  const link=wide.webRender.links[0] as [number,string,number,number,number,number];
  const target=engine.hit(wide,link[2]+link[4]/2,link[3]+link[5]/2);
  assert.equal(navigationURL(target!.href,document.baseURL,document.url),new URL("./native-html/next.html",import.meta.url).href);
  assert.equal(target?.sourceNode,link[0]);
  const plan=await requestRenderPlan("svg-offscreen","rgba8unorm",wide,facts);
  assert.equal(plan.uniform.bindingType,"read-only-storage");
  assert.equal(plan.uniform.bytes,wide.data.length*4);
  assert(plan.commands.includes("copyTextureToBuffer"));assert(plan.commands.includes("unmap"));
});

Deno.test("published Lean owns session history and the key table",()=>{
  let h=engine.historyPush({entries:[],index:0},"a");
  assert.equal(h.canBack,false);
  h=engine.historyPush(h.history,"b");h=engine.historyPush(h.history,"c");
  assert.deepEqual(h.history,{entries:["a","b","c"],index:2});
  const back=engine.command(6,100,h.history);
  assert.equal(back.action,"back");assert.equal(back.url,"b");assert.equal(back.canForward,true);
  assert.equal(engine.command(7,100,h.history).url,null,"forward at the end loads nothing");
  const reload=engine.command(8,100,back.history);
  assert.equal(reload.url,"b");assert.deepEqual(reload.history,back.history);
  assert.deepEqual(engine.historyPush(back.history!,"d").history,{entries:["a","b","d"],index:2},"push keeps no forward entry");
  assert.equal(engine.keyCommand("mac","command","ArrowLeft"),6);
  assert.equal(engine.keyCommand("mac","command","]"),7);
  assert.equal(engine.keyCommand("other","alt","ArrowRight"),7);
  assert.equal(engine.keyCommand("other","command","ArrowRight"),null);
});
Deno.test("find in page: the built-in engine finds, counts and draws matches across inline elements",async()=>{
  const document=await prepareHTML(engine,new URL("./fixtures/find/find.html",import.meta.url).href);
  const at=(query:string,current=0)=>document.findInPage(800,600,{find:{query,current}}) as ReturnType<typeof engine.findInPage>;
  assert.equal(at("quick").count,3,"case folded: quick, QUICK and quick<em>ly</em>");
  assert.equal(at("lazy").count,1,"la<i>zy</i>: across an inline element");
  assert.equal(at("LO   WN").count,0);
  assert.equal(at("brown fox").count,1,"a word gap is a space");
  assert.equal(at("zzz").count,0);assert.deepEqual(at("zzz").rects,[]);
  const second=at("quick",1),first=at("quick",0);
  assert.equal(second.current,1);assert.equal(at("quick",4).current,1,"the current match wraps");
  assert.equal(first.rects.length,1);assert(second.rects[0][1]>first.rects[0][1],"the second match is lower on the page");
  const plain=document.compile(800,600),marked=document.compile(800,600,{find:{query:"quick",current:0}});
  assert.equal(marked.primitiveCount,plain.primitiveCount+3,"one mark for each match");
  // The find field's text: Lean edits it; Return, Shift-Return and Escape step and close.
  assert.deepEqual(engine.findEdit("qu",{text:"ick"}),{query:"quick",step:"none"});
  assert.deepEqual(engine.findEdit("quick",{key:51}),{query:"quic",step:"none"});
  assert.equal(engine.findEdit("q",{key:36}).step,"next");
  assert.equal(engine.findEdit("q",{key:36,modifiers:1}).step,"previous");
  assert.equal(engine.findEdit("q",{key:53}).step,"close");
  // The menu commands of find, About and the File menu (WebSelection.commandName), and their keys.
  assert.deepEqual([32,41,42,43,44,45].map(id=>engine.command(id,100).action),["find","about","findNext","findPrevious","openFile","savePage"]);
  assert.equal(engine.command(32,100).refused,undefined,"find is implemented");
  assert.equal(engine.keyCommand("mac","command","g"),42);
  assert.equal(engine.keyCommand("mac","shift+command","g"),43);
});

Deno.test("published Lean owns zoom, selection and copied text",async()=>{
  const dir=await Deno.makeTempDir({prefix:"factoidal-native-select-"});
  try{
    await Deno.writeTextFile(dir+"/page.html",html('<p>Hello big world</p><p>Second <b>para</b></p>'));
    const document=await prepareHTML(engine,inputURL(dir+"/page.html",true));
    assert.deepEqual(engine.command(1,100),{action:"zoomIn",textScalePercent:110});
    assert.deepEqual(engine.command(2,100),{action:"zoomOut",textScalePercent:90});
    assert.deepEqual(engine.command(3,300),{action:"zoomReset",textScalePercent:100});
    assert.equal(engine.command(5,100).action,"selectAll");
    assert.equal(engine.pointerUp([10,10,11,10]),"click");
    assert.equal(engine.pointerUp([10,10,60,10]),"select");
    const plain=document.compile(400,200),big=document.compile(400,200,{textScalePercent:200});
    assert.notDeepEqual(plain.data,big.data,"zoom did not change the Lean scene");
    assert.equal(document.selectedText(400,200,{selection:"all"}),"Hello big world\nSecond para");
    assert.equal(document.selectedText(400,200),"");
    const run=(plain.webRender.glyphRuns as {text:string;glyphs:number[][]}[]).find(r=>r.text==="big")!;
    const [x,y]=[run.glyphs[0][1],run.glyphs[0][2]],end=run.glyphs.at(-1)!;
    assert.equal(document.selectedText(400,200,{selection:[x,y+2,end[1]+end[3],y+2]}),"big");
    const marked=document.compile(400,200,{selection:"all"});
    assert.equal(marked.primitiveCount,plain.primitiveCount+2,"one highlight for each selected line");
  }finally{await Deno.remove(dir,{recursive:true});}
});

Deno.test("actual files use Lean base and external stylesheet resolution",async()=>{
  const dir=await Deno.makeTempDir({prefix:"factoidal-native-html-"});
  try{
    await Deno.mkdir(dir+"/assets");await Deno.mkdir(dir+"/pages");
    const source=html('<base href="../assets/"><link rel="stylesheet" href="theme.css"><a href="next.html">AA BB CC</a>');
    await Deno.writeTextFile(dir+"/pages/index.html",source);
    await Deno.writeTextFile(dir+"/assets/theme.css","a{color:red;font-size:20px;line-height:24px}");
    const document=await prepareHTML(engine,inputURL(dir+"/pages/index.html",true));
    assert.equal(document.source,source);assert.equal(document.baseURL,pathToFileURL(dir+"/assets/").href);
    const artifact=document.compile(240,200);
    assert(artifact.webRender.links.every(row=>navigationURL(row[1] as string,document.baseURL,document.url)===pathToFileURL(dir+"/assets/next.html").href));
    assert(artifact.data.length>0);
    await Deno.writeTextFile(dir+"/assets/theme.css","a{color:blue;font-size:10px;line-height:14px}");
    const changed=(await prepareHTML(engine,inputURL(dir+"/pages/index.html",true))).compile(240,200);
    assert.notDeepEqual(changed.data,artifact.data,"external CSS bytes did not change the Lean scene");
  }finally{await Deno.remove(dir,{recursive:true});}
});

Deno.test("actual HTTP redirect, CSS and link retain final document base",async()=>{
  const seen:string[]=[];
  const source=html('<link rel="stylesheet" href="theme.css"><a href="next.html">A link</a>');
  const server=Deno.serve({hostname:"127.0.0.1",port:0,onListen:()=>{}},request=>{
    const path=new URL(request.url).pathname;seen.push(path);
    if(path==="/redirect")return new Response(null,{status:302,headers:{location:"/pages/index.html"}});
    if(path==="/pages/index.html")return new Response(source);
    if(path==="/pages/theme.css")return new Response("a{color:#2050b0}");
    return new Response("missing",{status:404});
  });
  try{
    const origin=`http://127.0.0.1:${server.addr.port}`;
    const document=await prepareHTML(engine,origin+"/redirect");
    assert.equal(document.source,source);assert.equal(document.url,origin+"/pages/index.html");
    const artifact=document.compile(240,160);
    assert(artifact.webRender.links.every(row=>navigationURL(row[1] as string,document.baseURL,document.url)===origin+"/pages/next.html"));
    assert.deepEqual(seen,["/redirect","/pages/index.html","/pages/theme.css"]);
    await assert.rejects(()=>readSource(origin+"/missing"),/HTTP 404/);
  }finally{await server.shutdown();}
});

Deno.test("Lean decides direct form redirects and the browser cookie fields",async()=>{
  const seen:{path:string;method:string;body:string;type:string|null;cookie:string|null}[]=[];
  const server=Deno.serve({hostname:"127.0.0.1",port:0,onListen(){}},async request=>{
    const path=new URL(request.url).pathname;
    seen.push({path,method:request.method,body:await request.text(),type:request.headers.get("content-type"),
      cookie:request.headers.get("cookie")});
    if(path==="/login"){
      const headers=new Headers({location:"/done"});
      headers.append("set-cookie","persist=1; Expires=Wed, 09 Jun 2038 10:18:14 GMT; Path=/");
      headers.append("set-cookie","session=2; HttpOnly; Path=/");
      return new Response(null,{status:303,headers});
    }
    if(path==="/repeat")return new Response(null,{status:307,headers:{location:"/done"}});
    return new Response("<p>done</p>");
  });
  try{
    let jar="";
    const cookies:DocumentCookies={async step(run){
      const next=await run(jar,"1");
      if(typeof next?.jar==="string")jar=next.jar;
      return next;
    }};
    const origin=`http://127.0.0.1:${server.addr.port}`;
    const body="q=snow%20day";
    for(const path of ["/login","/repeat"]){
      const page=await prepareHTML(engine,origin+path,undefined,undefined,{cookies,initiator:origin+"/form",
        request:{method:"POST",body}});
      assert.equal(page.url,origin+"/done");
    }
    const cookie="persist=1; session=2",type="application/x-www-form-urlencoded";
    assert.deepEqual(seen,[{path:"/login",method:"POST",body,type,cookie:null},
      {path:"/done",method:"GET",body:"",type:null,cookie},
      {path:"/repeat",method:"POST",body,type,cookie},
      {path:"/done",method:"POST",body,type,cookie}]);
    const kept=engine.cookies({action:"keep",jar,now:"1"}) as {jar?:string}|undefined;
    assert(kept?.jar?.includes("persist")&&!kept.jar.includes("session"));
  }finally{await server.shutdown();}
});

Deno.test("XML pages run their XSLT stylesheet in Lean, and refusals are visible",async()=>{
  for(const [name,title] of [["books-xslt1","Web standards reading (XSLT 1.0)"],["books-xslt4","XSLT 4 in a browser"],["books-svg","Web standards reading as a chart"]]){
    const document=await prepareHTML(engine,new URL(`./pages/${name}.xml`,import.meta.url).href);
    assert.equal(document.title,title);
    const artifact=document.compile(640,480);
    assert(artifact.primitiveCount>0);
    assert(artifact.webRender.links.some(row=>row[1]==="index.html"));
  }
  const dir=await Deno.makeTempDir({prefix:"factoidal-native-xslt-"});
  const page=dir+"/p.xml",sheet=dir+"/s.xsl",url=pathToFileURL(page).href;
  const xsl=(body:string,version="1.0")=>`<xsl:stylesheet version="${version}" xmlns:xsl="http://www.w3.org/1999/XSL/Transform">${body}</xsl:stylesheet>`;
  try{
    await Deno.writeTextFile(page,'<?xml version="1.0"?><?xml-stylesheet type="text/xsl" href="s.xsl"?><r/>');
    await assert.rejects(()=>prepareHTML(engine,url),/NotFound|No such file/);
    await Deno.writeTextFile(sheet,xsl('<xsl:template match="/"><p>x</p></xsl:template>',"9.0"));
    await assert.rejects(()=>prepareHTML(engine,url),/unsupported XSLT version/);
    await Deno.writeTextFile(sheet,xsl('<xsl:template name="f"><xsl:call-template name="f"/></xsl:template><xsl:template match="/"><xsl:call-template name="f"/></xsl:template>'));
    await assert.rejects(()=>prepareHTML(engine,url));
    await Deno.writeTextFile(sheet,xsl('<xsl:template name="f"><xsl:call-template name="f"/></xsl:template><xsl:template match="/"><xsl:call-template name="f"/></xsl:template>',"3.0"));
    await assert.rejects(()=>prepareHTML(engine,url));
    // The engine must still work after a refused stylesheet.
    assert((await prepareHTML(engine,new URL("./pages/books-xslt1.xml",import.meta.url).href)).compile(640,480).primitiveCount>0);
    await Deno.writeTextFile(page,'<?xml version="1.0"?><?xml-stylesheet type="text/xsl" href="file:///etc/hosts"?><r/>');
    await assert.rejects(()=>prepareHTML(engine,url));
    assert.throws(()=>navigationURL("file:///etc/hosts","https://example.test/p.xml","https://example.test/p.xml"),/Remote HTML cannot/);
  }finally{await Deno.remove(dir,{recursive:true});}
});

Deno.test("scripts are refused, and unsupported CSS and layout are not",async()=>{
  const dir=await Deno.makeTempDir({prefix:"factoidal-native-html-refusal-"});
  const path=dir+"/page.html",url=pathToFileURL(path).href;
  try{
    await Deno.writeTextFile(path,html('<script>throw Error("must not execute")</script><p>Text</p>'));
    await assert.rejects(()=>prepareHTML(engine,url),/does not execute scripts|need the QuickJS guest module/);
    await Deno.writeTextFile(path,html('<script type="application/ld+json">{"name":"inert"}</script><p>Text</p>'));
    assert((await prepareHTML(engine,url)).compile(240,160).data.length>0);
    // CSS we can not use is dropped, as in any browser: the page still shows.
    await Deno.writeTextFile(path,html("<p>Text</p>","p{font-family:Arial}.a > b{color:red}@media (max-width:1px){p{color:red}}"));
    assert((await prepareHTML(engine,url)).compile(240,160).data.length>0);
    await Deno.writeTextFile(path,html('<div style="display:grid">Unsupported grid</div>'));
    assert((await prepareHTML(engine,url)).compile(240,160).data.length>0);
  }finally{await Deno.remove(dir,{recursive:true});}
});

Deno.test("a live frame paints the same data as a full frame, with one probe",()=>{
  const source=html("<h1>Live</h1><p>frame</p>");
  const full=engine.compile(source,400,300,{}),live=engine.compile(source,400,300,{live:true});
  assert.equal(full.checks.length,6);
  assert.equal(live.checks.length,1);
  assert.deepEqual(live.data,full.data);
  assert.deepEqual(live.tiles,full.tiles);
  assert.equal(live.wgsl,full.wgsl);
  assert.deepEqual(live.checks[0],full.checks.find(p=>p.x===200&&p.y===150));
});

Deno.test("the bytes Lean sends are the floats of the text form, exactly",async()=>{
  for(const name of ["index.html","settings.html"]){
    const source=await Deno.readTextFile(new URL("./pages/"+name,import.meta.url));
    const options={url:"file:///"+name,resources:[]};
    const bytes=engine.compile(source,800,600,options),text=engine.compile(source,800,600,{...options,binary:false});
    assert.ok(bytes.data instanceof Float32Array&&Array.isArray(text.data));
    assert.equal(bytes.data.length,text.data.length);
    assert.deepEqual([...bytes.data],[...new Float32Array(text.data)]);
  }
});

Deno.test("the first website renders from its mirror, with its links",async()=>{
  const root=new URL("../../../third_party/testing/old-web/info.cern.ch/",import.meta.url);
  const pages:string[]=[];
  const walk=async(dir:URL,path:string)=>{for await(const entry of Deno.readDir(dir)){
    if(entry.isDirectory)await walk(new URL(entry.name+"/",dir),path+entry.name+"/");else pages.push(path+entry.name);
  }};
  await walk(root,"");
  assert(pages.length>=23);
  for(let index=0;index<pages.length;index++){
    const path=pages[index];
    // One engine would run out of memory on the whole set: a known render leak.
    if(index%10===9)engine=await loadHTML();
    const frame=(await prepareHTML(engine,new URL(path,root).href)).compile(1000,800);
    assert(frame.data.length>0,path);
  }
});

Deno.test("a font file draws the page through Lean alone, and no text stops it",async()=>{
  const fonts=await loadHTML();
  const page=html("<h1>World Wide Web</h1><p>office AVATAR</p><p style='font-size:13.5px'>fractional size</p><p>שלום سلام ∑ 你好</p>");
  const options={url:"https://example.test/",resources:[]};
  const bitmap=fonts.compile(page,800,500,options);
  const font=new URL("../../../third_party/fonts/noto-sans/NotoSans-Regular.ttf",import.meta.url);
  assert.deepEqual(await loadFontFile(fonts,font.pathname,"Noto Sans"),{family:"Noto Sans",glyphs:3884,fonts:1});
  const first=fonts.compile(page,800,500,options);
  assert.notDeepEqual(first.data,bitmap.data);
  assert.ok(first.primitiveCount<bitmap.primitiveCount,"one primitive for each glyph, not for each bitmap cell");
  assert.deepEqual(fonts.compile(page,800,500,options).data,first.data,"the held words draw the same page");
  assert.throws(()=>fonts.fontLoad("not base64!","x","y"),/invalid base64/);
  assert.throws(()=>fonts.fontLoad(btoa("not a font at all"),"x","y"),/font\.file/);
});

Deno.test("resource size, resource count, cancellation and URL schemes are bounded",async()=>{
  const dir=await Deno.makeTempDir({prefix:"factoidal-native-html-limits-"});
  try{
    const path=dir+"/page.html",url=pathToFileURL(path).href;
    await Deno.writeTextFile(path,"x".repeat(2*1048576));
    assert.equal((await readSource(url)).bytes,2*1048576,"a 2 MiB page is read");
    await Deno.writeTextFile(path,"x".repeat(16*1048576+1));
    await assert.rejects(()=>readSource(url),/exceeds 16 MiB/);
    await Deno.writeTextFile(path,html(Array.from({length:65},(_,n)=>`<link rel="stylesheet" href="${n}.css">`).join("")));
    await assert.rejects(()=>prepareHTML(engine,url),/64 external stylesheets/);
    const controller=new AbortController();controller.abort();
    await assert.rejects(()=>prepareHTML(engine,url,controller.signal),/abort/i);
    await Deno.writeFile(path,new Uint8Array([0x63,0x61,0x66,0xe9]));
    assert.equal((await readSource(url,undefined,engine.decodeDocument)).source,"café");
    const css="/*"+"x".repeat(7*1048576)+"*/";
    await Deno.writeTextFile(path,html(Array.from({length:5},(_,n)=>`<link rel="stylesheet" href="${n}.css">`).join("")));
    for(let n=0;n<5;n++)await Deno.writeTextFile(dir+`/${n}.css`,css);
    await assert.rejects(()=>prepareHTML(engine,url),/stylesheets exceed 32 MiB/);
    assert.throws(()=>inputURL("javascript:alert(1)"),/file, HTTP and HTTPS/);
    assert.throws(()=>inputURL("https://name:secret@example.invalid/"),/Credentials/);
    assert.throws(()=>inputURL("file://remotehost/private/file.html"),/Remote file URL hosts/);
    assert.throws(()=>navigationURL("file:///etc/passwd","https://example.test/","https://example.test/"),/Remote HTML cannot/);
    assert.throws(()=>navigationURL("local.css","file:///etc/","https://example.test/"),/Remote HTML cannot/);
  }finally{await Deno.remove(dir,{recursive:true});}
});
Deno.test("the interactive FOAF graph runs as a browser page through Lean",async()=>{
  const engine=await loadHTML(),shell={scale:1,tabs:[{title:"FOAF graph"}]};
  const rdf=await Deno.readTextFile(new URL("./pages/foaf-demo.ttl",import.meta.url));
  const start=engine.graphStart(rdf,1000,680,shell);
  assert.ok(start.commands.includes("render")&&start.commands.includes("startClock"));
  const position=(model:string)=>JSON.parse(model).positions as number[][];
  const [x,y]=position(start.model)[3];
  // Window pixels of an app point: the chrome is above, and the app is 1000 by 700 inside.
  const top=65,screenY=(v:number)=>Math.round(v*(680-top)/700+top);
  const press=engine.graphEvent(start.model,2,x,screenY(y),1000,shell);
  assert.equal(JSON.parse(press.model).selection,4);
  const moved=engine.graphEvent(press.model,3,x-30,screenY(y),1000,shell);
  assert.notDeepEqual(position(moved.model)[3],[x,y]);
  // A node may not cover another: a drag stops at the last legal position.
  let crowded=moved.model;
  const target=position(crowded)[0];
  for(let i=1;i<=40;i++){
    const [px,py]=position(crowded)[3];
    crowded=engine.graphEvent(crowded,3,Math.round(px+(target[0]-px)/4),screenY(py+(target[1]-py)/4),1000,shell).model;
  }
  const stopped=position(crowded)[3];
  assert.ok(Math.abs(stopped[0]-target[0])>100||Math.abs(stopped[1]-target[1])>60,`node 3 covers node 0: ${stopped} ${target}`);
  const held=engine.graphEvent(crowded,3,target[0],screenY(target[1]),1000,shell);
  assert.deepEqual(position(held.model)[3],stopped);
  // It can still move away.
  const freed=engine.graphEvent(held.model,3,x,screenY(y),1000,shell);
  assert.notDeepEqual(position(freed.model)[3],stopped);
  const page=engine.graphPage(crowded);
  assert.match(page,/<svg/);
  const fromText=engine.compile(page,1000,680,{url:"foafnaut:graph",resources:[],shell});
  assert.ok(fromText.primitiveCount>100);
  // The frame from the model with no SVG text (`graphModel`) is the frame of the page text.
  for(const model of [crowded,held.model,freed.model]){
    for(const options of [{shell},{shell,checks:false,binary:true},{shell:{...shell,scroll:200},checks:false,binary:true}]){
      const text=engine.compile(engine.graphPage(model),1000,680,{url:"foafnaut:graph",resources:[],...options});
      const direct=engine.compile("",1000,680,{url:"foafnaut:graph",resources:[],graphModel:model,...options});
      assert.equal(JSON.stringify(direct),JSON.stringify(text));
    }
  }
  // The graph is a page of the session history (issue 1268).
  assert.deepEqual(engine.shellLink("foafnaut:graph"),{go:"page",url:"foafnaut:graph"});
  assert.deepEqual(engine.shellSubmit(":graph"),{go:"page",url:"foafnaut:graph"});
  // The pointer (issue 1268): the hand over a person, the arrow over the empty canvas.
  assert.equal(engine.pointerCursor({shell,x,y:screenY(y),width:1000,model:start.model}),"hand");
  assert.equal(engine.pointerCursor({shell,x:3,y:676,width:1000,model:start.model}),"arrow");
});

Deno.test("compile in a worker answers what the main-thread engine answers, and every readback command is filtered by name",async()=>{
  const document=await prepareHTML(engine,new URL("./native-html/default.html",import.meta.url).href);
  const request=document.request(640,400,{textScalePercent:125});
  const local=engine.compile(request.source,640,400,request.options);
  const client=await startCompileWorker();
  try{
    const remote=await client.compile(request.source,640,400,request.options);
    assert.equal(remote.artifact.wgsl,local.wgsl);
    assert.deepEqual([...remote.artifact.data],[...local.data]);
    assert.deepEqual(remote.artifact.checks,local.checks);
    // A Lean error comes back as an error and does not stop the worker.
    await assert.rejects(client.compile("",0,0,{}));
    assert(client.alive);
  }finally{client.terminate();}
  const plan=await requestRenderPlan("svg-offscreen","rgba8unorm",local,facts);
  // Commands left after the filter draw and submit; none of them reads the window back.
  const kept=plan.commands.filter(command=>!READBACK_COMMANDS.has(command));
  assert(kept.includes("draw")&&kept.includes("submit"));
  assert(plan.commands.filter(command=>READBACK_COMMANDS.has(command)).length>=3);
});

Deno.test("a low-priority layers call runs after ordinary calls, a newer one replaces it, and dropLow drops it",async()=>{
  const document=await prepareHTML(engine,new URL("./native-html/default.html",import.meta.url).href);
  const at=(scroll:number)=>document.request(640,400,{textScalePercent:125,shell:{tabs:[{title:""}],active:0,address:document.url,cursor:0,focused:false,
    canBack:false,canForward:false,loading:false,scale:1,theme:"next",pages:1,scroll}} as Record<string,unknown>);
  const client=await startCompileWorker();
  try{
    const order:string[]=[];
    const first=at(0),second=at(500),third=at(900);
    // The ordinary call is sent first and runs first. While it runs, two low calls are sent:
    // the second replaces the first, which is answered undefined (dropped).
    const ordinary=client.compileLayers(first.source,640,400,first.options).then(()=>order.push("ordinary"));
    const old=client.prefetchLayers(second.source,640,400,second.options).then(answer=>{order.push(answer?"old":"old-dropped");return answer;});
    const newer=client.prefetchLayers(third.source,640,400,third.options).then(answer=>{order.push(answer?"newer":"newer-dropped");return answer;});
    const after=client.compileLayers(first.source,640,400,first.options).then(()=>order.push("ordinary2"));
    const [,oldAnswer,newerAnswer]=await Promise.all([ordinary,old,newer,after]);
    assert.equal(oldAnswer,undefined);
    assert(newerAnswer);
    // The replaced low call is answered undefined when the newer one arrives (the queue drops it
    // at once), so its place in the order is not fixed. The second ordinary call was sent after
    // the low call and still ran before it.
    assert.deepEqual(order.filter(o=>o!=="old-dropped"),["ordinary","ordinary2","newer"]);
    assert(order.includes("old-dropped"));
    assert.equal(client.pending,0);
    // The prefetched band is Lean's answer for that request, the same as an ordinary call.
    const direct=await client.compileLayers(third.source,640,400,third.options);
    assert.deepEqual(newerAnswer.layers.layers,direct.layers.layers);
    assert.deepEqual([...newerAnswer.layers.page.data],[...direct.layers.page.data]);
    // dropLow drops a low call that has not started.
    const busy=client.compileLayers(first.source,640,400,first.options);
    const dropped=client.prefetchLayers(second.source,640,400,second.options);
    client.dropLow();
    await busy;
    assert.equal(await dropped,undefined);
  }finally{client.terminate();}
});

// Press acknowledgement and :active (issue 1268). A shortfall is an expected failure that names
// its issue and fails the run when it passes.
const xfail=(name:string,issue:string,fn:()=>void|Promise<void>)=>Deno.test(`xfail: ${name} (${issue})`,async()=>{
  let passed=false;
  try{await fn();passed=true;}catch(error){console.log(`xfail ${name} (${issue}): ${String(error).split("\n")[0]}`);}
  if(passed)throw new Error(`unexpected pass: flip to an assertion and close ${issue}`);
});
const pressShell={tabs:[{title:"t"}],active:0,address:"a",cursor:0,focused:false,canBack:false,canForward:false,loading:false,scale:1,theme:"next",pages:1,scroll:0};
const pressPage=html(`<p><a href="next.html">Next page</a> <button>OK</button></p>`);
const pressOptions={textScalePercent:100,shell:pressShell};

Deno.test("Lean address menu: a finger's tap, a long press or a right click on the bar opens it; Copy and Paste and go",()=>{
  // The bar of a 1000 px window is at (136,30); a mouse click does not open the menu.
  assert.equal(engine.shellMenu(pressShell,300,40,1000,"tap",true).menu,true);
  assert.equal(engine.shellMenu(pressShell,300,40,1000,"tap",false).menu,false);
  assert.equal(engine.shellMenu(pressShell,300,40,1000,"context").menu,true);
  assert.equal(engine.shellMenu(pressShell,70,40,1000,"hold").menu,false);
  assert.deepEqual(engine.shellActions(pressShell,1000),[]);
  const focused=engine.shellEdit(pressShell,"focus","https://example.org/a");
  const open=engine.shellEdit({...pressShell,...focused,focused:true},"menu");
  assert.equal(open.menu,true);
  const actions=engine.shellActions({...pressShell,...open,focused:true},1000);
  assert.deepEqual(actions.map(action=>action.action),["copy","paste"]);
  assert.equal(actions[0].text,"https://example.org/a");
  const [x,y,w,h]=actions[1].rect;
  assert.equal(engine.press({...pressShell,...open,focused:true},x+Math.floor(w/2),y+Math.floor(h/2),1000,0,[]).control,"pasteGo");
  const pasted=engine.shellEdit({...pressShell,...open,focused:true},"pasteGo","  example.org/b\n");
  assert.equal(pasted.go,"example.org/b");assert.equal(pasted.menu,false);
  assert.equal(engine.gesture({action:"hold",startX:10,startY:10,x:14,y:13,elapsed:600}).phase as string,"hold");
  assert.equal(engine.gesture({action:"hold",startX:10,startY:10,x:14,y:13,elapsed:300}).phase as string,"pending");
});

Deno.test("Lean press: a chrome button and a link, with the rectangles the composite darkens",()=>{
  assert.deepEqual(engine.press(pressShell,70,40,1000,0,[]),{control:"reload",rects:[[64,30,28,28]]});
  assert.deepEqual(engine.press(pressShell,10,40,1000,0,[]),{control:"back",rects:[]});
  const layers=engine.compileLayers(pressPage,600,400,pressOptions);
  const link=layers.page.webRender.links[0] as [number,string,number,number,number,number];
  const top=layers.layers.top,y=Math.round(link[3]+link[5]/2);
  const answer=engine.press(pressShell,Math.round(link[2]+link[4]/2),y+top,600,y,layers.page.webRender.links as unknown[]);
  assert.equal(answer.control,null);assert.equal(answer.sourceNode,link[0]);assert.equal(answer.href,"next.html");
  assert(answer.rects.length>=1);
  assert.equal(answer.rects[0][1],Math.floor(link[3])+top);
  assert.equal(layers.layers.hoverRules,false);
  // A frame with the link active is drawn otherwise; so is one with the reload button pressed,
  // and that one changes only the chrome layer.
  const active=engine.compileLayers(pressPage,600,400,{...pressOptions,active:link[0]});
  assert.notDeepEqual([...active.page.data],[...layers.page.data]);
  const sunk=engine.compileLayers(pressPage,600,400,{...pressOptions,shell:{...pressShell,pressed:"reload"}});
  assert.notDeepEqual([...sunk.chrome.data],[...layers.chrome.data]);
  assert.deepEqual([...sunk.page.data],[...layers.page.data]);
  const hovering=engine.compileLayers(html(`<p><a href="n">N</a></p>`,"a:hover{color:red}"),600,400,pressOptions);
  assert.equal(hovering.layers.hoverRules,true);
});

xfail("press on a page button gives its node","https://github.com/danbri/factoidal/issues/1277",()=>{
  const layers=engine.compileLayers(pressPage,600,400,pressOptions);
  const run=(layers.page.webRender.glyphRuns as {text:string;glyphs:number[][]}[]).find(r=>r.text==="OK")!;
  const x=Math.round(run.glyphs[0][1]+3),y=Math.round(run.glyphs[0][2]+5);
  const answer=engine.press(pressShell,x,y+layers.layers.top,600,y,layers.page.webRender.links as unknown[]);
  assert.equal(typeof answer.sourceNode,"number");
});
xfail("hover on a paragraph gives its node","https://github.com/danbri/factoidal/issues/1277",()=>{
  const frame=engine.compile(html(`<p>Plain text</p>`,"p:hover{color:red}"),600,400,{textScalePercent:100});
  assert.notEqual(engine.hit(frame,20,10),null);
});
