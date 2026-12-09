// portfolio-xslt.ts: run the XSLT stylesheet that an XML page names, with the engine's own
// operations (xmlStylesheet, xslt: the same calls as prepareHTML in native_html_document.ts), and
// write the result as an HTML file, so that tools/portfolio-check.py can draw it with
// ours-capture.ts (which adds its measuring script to an HTML page; an XML page with that script
// would not be well formed). Issue https://github.com/danbri/factoidal-core/issues/1570.
//
//   deno run -A --unstable-ffi tools/portfolio-xslt.ts --native-engine LIB --xml FILE --out FILE.html
import {loadHTML} from "../labs/demos/foafnaut/native_html_engine.ts";
import {readSource} from "../labs/demos/foafnaut/native_html_document.ts";

const args = Deno.args, opt = (n: string) => { const i = args.indexOf(n); return i < 0 ? "" : args[i + 1]; };
const library = opt("--native-engine"), xmlPath = opt("--xml"), outPath = opt("--out");
if (!library || !xmlPath || !outPath) { console.error("--native-engine LIB --xml FILE --out FILE"); Deno.exit(2); }
const engine = await loadHTML(library);
const url = new URL(xmlPath, `file://${Deno.cwd()}/`).href;
const source = await Deno.readTextFile(new URL(url));
const xml = await engine.xmlStylesheet(source, {url}) as {url?: string};
if (!xml.url) { console.error(`${xmlPath}: no xml-stylesheet processing instruction`); Deno.exit(1); }
const sheet = await readSource(xml.url);
const made = await engine.xslt(source, {url, stylesheet: sheet.source, stylesheetURL: sheet.url}) as {source: string; syntax?: string};
await Deno.writeTextFile(outPath, made.source);
console.log(JSON.stringify({xml: url, stylesheet: sheet.url, syntax: made.syntax ?? null, bytes: made.source.length}));
