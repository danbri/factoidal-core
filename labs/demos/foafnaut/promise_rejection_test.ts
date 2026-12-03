// Unhandled promise rejections on BubblePopJS (HTML "notify about rejected promises", section
// 8.1.5.7; ECMA-262 HostPromiseRejectionTracker, section 27.2.1.9). After a microtask checkpoint
// the engine fires `unhandledrejection` at the window for each promise that was rejected with no
// handler and got none since; when no listener cancels the event, the reason's string form is an
// entry of the turn answer's `errors`, as a browser writes it to its console. Before this, such a
// rejection was not reported at all: on the iPhone ident page an exception thrown in a `.then`
// callback after `resume()` stopped the sound with no trace in the answers.
// Also checks the turn answer's fields `activated`, `audioActivated` and `audio`.
// Needs the native library (`build-web-render.sh --native`; `WEB_RENDER_LIB=` names another).
// Run: deno test --no-check --unstable-ffi -A promise_rejection_test.ts
import {strict as assert} from "node:assert";
import {loadHTML,type ScriptTurn} from "./native_html_engine.ts";

const lab=new URL("./",import.meta.url).pathname;
const library=(()=>{try{const e=Deno.env.get("WEB_RENDER_LIB");if(e)return e;}catch{/* no env permission */}
  return lab+`.build/web-render/engines/libweb-render.${Deno.build.os==="darwin"?"dylib":"so"}`;})();
const noLibrary=(()=>{try{Deno.statSync(library);return false;}catch{return true;}})();

type Turn=ScriptTurn&{activated?:number|null,audioActivated?:boolean,audio?:{ctx:number,state:string}[]};

const page=`<!doctype html><title>rejections</title><script>
window.addEventListener("unhandledrejection", e => {
  console.log("event " + String(e.reason) + " " + (e.promise instanceof Promise) + " " + e.cancelable);
  if (String(e.reason).includes("canceled")) e.preventDefault();
});
Promise.reject(new TypeError("first"));
const handled = Promise.reject(new Error("handled at once")); handled.catch(() => {});
Promise.reject("canceled by the listener");
(async () => { throw new RangeError("from an async function"); })();
Promise.resolve(1).then(() => { throw new Error("in a then callback"); });
new Promise((_, reject) => setTimeout(() => reject(new SyntaxError("in a timer")), 5));
const late = Promise.reject(new Error("handled in a timer"));
setTimeout(() => late.catch(() => {}), 1);
</script>`;

Deno.test({name:"unhandled rejections: unhandledrejection, then the reason in errors",ignore:noLibrary,async fn(){
  const engine=await loadHTML(library,"bytes",{session:true});
  const start=engine.scriptSession(page,{action:"start",url:"file:///rejections.html",resources:[],engine:"bubblepop",
    instructionsPerMs:1e12,full:true}) as Turn;
  // the start turn: the script's rejections, after its checkpoint, in the order they were rejected
  // (the `then` callback runs in the checkpoint, after the script); "handled in a timer" is reported
  // too (no handler at the checkpoint, as in browsers)
  assert.deepEqual(start.errors,["TypeError: first","RangeError: from an async function",
    "Error: handled in a timer","Error: in a then callback"],JSON.stringify(start.errors));
  assert.ok(start.logs.includes("event TypeError: first true true"),JSON.stringify(start.logs));
  assert.ok(start.logs.includes("event canceled by the listener true true"),JSON.stringify(start.logs));
  assert.ok(!start.logs.some(l=>l.includes("handled at once")),JSON.stringify(start.logs));
  // the turn answer's activation and audio fields: no activation yet, no context
  assert.equal(start.activated,null);
  assert.equal(start.audioActivated,false);
  assert.deepEqual(start.audio,[]);
  const session=start.session;
  const later=engine.scriptSession("",{action:"advance",session,ms:20,full:true}) as Turn;
  assert.deepEqual(later.errors,["SyntaxError: in a timer"],JSON.stringify(later.errors));
  const quiet=engine.scriptSession("",{action:"advance",session,ms:20,full:true}) as Turn;
  assert.deepEqual(quiet.errors,[]);
  engine.endSession?.();
}});
