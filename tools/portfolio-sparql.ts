// portfolio-sparql.ts: the browser's built-in SPARQL engine (WebSparql.lean, foafnaut://sparql)
// called through the engine's own operations, for portfolio page 3b
// (https://github.com/danbri/factoidal-core/issues/1570). For each example query of the built-in
// page it writes the answer rows (sparqlExplain on the built-in FOAF dataset), and it writes the
// HTML of foafnaut://sparql for the first example (sparqlPage), so tools/portfolio-check.py can
// draw it and compare the rows with an independent SPARQL engine.
//
//   deno run -A --unstable-ffi tools/portfolio-sparql.ts --native-engine LIB --out DIR
import {loadHTML} from "../labs/demos/foafnaut/native_html_engine.ts";

const args = Deno.args, opt = (n: string) => { const i = args.indexOf(n); return i < 0 ? "" : args[i + 1]; };
const library = opt("--native-engine"), out = opt("--out");
if (!library || !out) { console.error("--native-engine LIB --out DIR"); Deno.exit(2); }
const engine = await loadHTML(library);
const info = engine.sparqlInfo();
const examples = info.examples.map(ex => {
  const e = engine.sparqlExplain({query: ex.query, dataset: "foaf", run: true});
  return {name: ex.name, query: ex.query, form: e.form, vars: e.vars, rows: e.rows, rowCount: e.rowCount,
          operators: e.operators.length, ns: e.ns};
});
const page = engine.sparqlPage("q=" + encodeURIComponent(info.examples[0].query));
await Deno.mkdir(out, {recursive: true});
await Deno.writeTextFile(`${out}/sparql-page.html`, page.source);
await Deno.writeTextFile(`${out}/sparql.json`, JSON.stringify({engine: info.engine, datasets: info.datasets, examples}, null, 1));
console.log(JSON.stringify({examples: examples.length, page: page.title}));
