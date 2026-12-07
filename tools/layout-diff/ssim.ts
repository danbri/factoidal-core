// ssim.ts: the real-page survey's layout similarity (labs/demos/foafnaut/realpages/visual.ts,
// pageSimilarity: SSIM of the grey pictures shrunk to 1/16, flat windows left out) for a list of
// picture pairs, for tools/layout-diff.py. Reads JSON [[ours.png, reference.png], ...] on
// standard input; writes one number (or null) per pair, as a JSON array.
import {pageSimilarity} from "../../labs/demos/foafnaut/realpages/visual.ts";

const pairs=JSON.parse(new TextDecoder().decode(await new Response(Deno.stdin.readable).arrayBuffer())) as [string,string][];
const out:(number|null)[]=[];
for(const [a,b] of pairs){
  try{out.push(Math.round(await pageSimilarity(await Deno.readFile(a),await Deno.readFile(b),0)*1000)/1000);}catch{out.push(null);}
}
console.log(JSON.stringify(out));
