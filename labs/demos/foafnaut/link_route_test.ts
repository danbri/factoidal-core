// Generated navigation cases go to Lean's shellRoute operation. The host adapter must forward
// to Lean, and must disable routing when an older engine does not provide the operation.
 // Wasm engine, and the native library when it is built. Run with --allow-read --allow-ffi.
import {strict as assert} from "node:assert";
import {loadHTML,type HTMLEngine} from "./native_html_engine.ts";
import {createRouter} from "../../../docs/web/hub/foafnaut/link-route.mjs";
import {linkCases} from "./link_route_cases.ts";

const library=new URL("./.build/web-render/engines/libweb-render.dylib",import.meta.url).pathname;
const noLibrary=(()=>{try{Deno.statSync(library);return false;}catch{return true;}})();

function routeDecisions(engine:HTMLEngine){
  const cases=linkCases();
  assert(cases.length>=3000,`only ${cases.length} links`);
  const kinds:Record<string,number>={};
  for(const link of cases){
    const lean=engine.shellRoute(link);
    kinds[lean.route]=(kinds[lean.route]??0)+1;
    // foafnaut_never_system and system_only_pressed: handing off needs the Outside-page press.
    if(lean.route==="system"){
      assert(!/^\\s*foafnaut:/i.test(link.href),`foafnaut: link handed to the system: ${link.href}`);
      assert(link.outside!==""&&link.outside===lean.url,`system without a press: ${lean.url} (outside ${JSON.stringify(link.outside)})`);
      const url=new URL(lean.url);
      assert(["mailto:","tel:","sms:"].includes(url.protocol)||(["http:","https:"].includes(url.protocol)&&url.origin!==link.origin),`system: ${lean.url}`);
    }
    if(link.origin===""&&/^https?:$/.test((()=>{try{return new URL(lean.url??"").protocol;}catch{return "";}})()))
      assert(lean.route==="navigate"||lean.route==="refuse",`native web address not in the tab: ${JSON.stringify(lean)}`);
    // One canonical address for each built-in page: `foafnaut://NAME` (owner, 2026-12-06), or
    // the site's own settings.html; `about:blank` and `about:srcdoc` never name such a page.
    if(lean.route==="page")assert(lean.url.startsWith("foafnaut://")||lean.url.endsWith("/settings.html"),`page not canonical: ${lean.url}`);
    if(/^about:(blank|srcdoc)$/.test(link.href))assert(lean.route==="refuse",`${link.href}: ${JSON.stringify(lean)}`);
    if(lean.route==="command"&&["search-engine","permit-audio","encoding"].includes(lean.name))
      assert(link.base.endsWith("/settings.html"),`${lean.name} given outside Settings: ${link.base}`);
  }
  for(const kind of ["page","graph","navigate","outside","system","command","refuse"])
    assert(kinds[kind]>0,`no ${kind} route`);
  console.log(JSON.stringify({links:cases.length,routes:kinds}));

  // The adapter forwards current-engine decisions. It does not recreate them for older engines.
  const leanRouter=createRouter((request:Record<string,unknown>)=>engine.shellRoute(request));
  const oldRequests:Record<string,unknown>[]=[];
  const oldRouter=createRouter((request:Record<string,unknown>)=>{oldRequests.push(request);throw new Error("unknown document operation: shellRoute");});
  assert.equal(leanRouter.lean,true);
  assert.equal(oldRouter.lean,false);
  for(const link of cases.filter((_,i)=>i%7===0)){
    assert.deepEqual(leanRouter.route(link),engine.shellRoute(link));
    assert.equal(oldRouter.route(link),undefined);
  }
  assert.equal(oldRouter.address({address:":graph"}),undefined);
  assert.equal(oldRequests.length,1,"older-engine detection must not run a JavaScript router");

  const site={origin:"https://danbri.github.io",pages:"https://danbri.github.io/p/",files:false,base:"https://danbri.github.io/p/index.html"};
  assert.deepEqual(leanRouter.address({...site,address:":graph"}),{route:"graph",url:"foafnaut://graph"});
  assert.deepEqual(leanRouter.address({...site,address:"foafnaut://sparql/q=ASK"}),{route:"page",name:"sparql",url:"foafnaut://sparql/q=ASK"});
  // With no default search engine, words open the browser's own search page.
  assert.deepEqual(leanRouter.address({...site,address:"lean browser"}),{route:"page",name:"search",url:"foafnaut://search/lean+browser"});
  assert.deepEqual(leanRouter.address({...site,address:"lean browser",search:"none"}),{route:"page",name:"search",url:"foafnaut://search/lean+browser"});
  assert.deepEqual(leanRouter.address({...site,address:"lean browser",search:"mojeek"}),{route:"outside",url:"https://www.mojeek.com/search?q=lean+browser"});
  assert.deepEqual(leanRouter.address({origin:"",pages:"file:///p/",files:true,base:"file:///p/index.html",address:"lean browser",search:"https://example.org/s?q=%s"}),
    {route:"navigate",url:"https://example.org/s?q=lean+browser"});
  assert.deepEqual(leanRouter.address({...site,address:"github.com/danbri"}),{route:"outside",url:"https://github.com/danbri"});
  assert.deepEqual(leanRouter.address({origin:"",pages:"file:///p/",files:true,base:"file:///p/index.html",address:"duckduckgo.com"}),{route:"navigate",url:"https://duckduckgo.com/"});
  assert.deepEqual(leanRouter.address({...site,outside:"https://example.org/",address:"https://example.org/"}),{route:"outside",url:"https://example.org/"});
}
/** Typing words in the address bar makes no network request: the route, the search page
and the settings section are answered by the engine alone. Any fetch, XMLHttpRequest,
WebSocket or connection in the meantime fails the test. */
async function wordsStayLocal(engine:HTMLEngine){
  const calls:string[]=[];
  const saved={fetch:globalThis.fetch,connect:Deno.connect,connectTls:Deno.connectTls,XHR:(globalThis as Record<string,unknown>).XMLHttpRequest,WS:globalThis.WebSocket};
  const trap=(name:string)=>(...args:unknown[])=>{calls.push(`${name} ${String(args[0])}`);throw new Error(`network: ${name}`);};
  globalThis.fetch=trap("fetch") as typeof fetch;
  (Deno as unknown as Record<string,unknown>).connect=trap("connect");(Deno as unknown as Record<string,unknown>).connectTls=trap("connectTls");
  (globalThis as Record<string,unknown>).XMLHttpRequest=trap("XMLHttpRequest");(globalThis as Record<string,unknown>).WebSocket=trap("WebSocket");
  try{
    for(const site of [{origin:"https://danbri.github.io",pages:"https://danbri.github.io/p/",files:false,base:"https://danbri.github.io/p/index.html"},
      {origin:"",pages:"file:///p/",files:true,base:"file:///p/index.html"}]){
      for(const words of ["lean browser","privacy","caf\u00e9 au lait","what is 2+2?","a <b> & \"c\""]){
        const route=engine.shellRoute({...site,address:words});
        assert(route.route==="page"&&route.url.startsWith("foafnaut://search/"),`${words}: ${JSON.stringify(route)}`);
        const page=engine.searchPage({argument:route.url.slice("foafnaut://search/".length),tabs:[{url:"https://example.org/privacy",title:"Privacy notes"}],resources:[],state:false,search:""});
        assert(page.source.includes("You typed: "),page.source.slice(0,200));
        assert(!/duckduckgo|google\.com|bing\.com/i.test(page.source),"a search engine on the page with none chosen");
        assert(page.source.includes("foafnaut://settings"),"no way to Settings");
        if(words==="privacy")assert(page.source.includes("https://example.org/privacy"),"open tab not found");
      }
    }
    const choices=engine.searchChoices("")??"";
    assert(choices.includes('class="chosen" href="foafnaut://search-engine/none"'),"an engine is preselected");
  }finally{
    globalThis.fetch=saved.fetch;(Deno as unknown as Record<string,unknown>).connect=saved.connect;(Deno as unknown as Record<string,unknown>).connectTls=saved.connectTls;
    (globalThis as Record<string,unknown>).XMLHttpRequest=saved.XHR;globalThis.WebSocket=saved.WS;
  }
  assert.deepEqual(calls,[],`network during typed words: ${calls.join(", ")}`);
}

Deno.test("Lean routes all generated links (Wasm)",async()=>{routeDecisions(await loadHTML());});
Deno.test("address bar: typed words make no network request (Wasm)",async()=>{await wordsStayLocal(await loadHTML());});
Deno.test({name:"Lean routes all generated links (native)",ignore:noLibrary,async fn(){routeDecisions(await loadHTML(library));}});
