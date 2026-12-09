// Instrument a page script for js-alloc/run.mjs: wrap each expression that makes a heap object
// in BubblePopJS (object and array literals, closures, `new`, allocating method calls, each
// for...of step and its iterator, spread) with __A(id, expr), and write the list of sites.
// BubblePopJS has no collector yet (https://github.com/danbri/factoidal-core/issues/1599), so
// each such object stays. Strings are values there, not heap objects, but `.slice` and
// `.split` are counted because they also make arrays. Usage:
//   node instrument.mjs SCRIPT.js OUT.js SITES.json LINE_BASE
// LINE_BASE: the number of lines of the HTML file before the script. acorn: ACORN_DIR.
import fs from "node:fs";
import { createRequire } from "node:module";
const require = createRequire((process.env.ACORN_DIR || "/opt/node-tools/node_modules") + "/");
const acorn = require("acorn"), walk = require("acorn-walk");
const [, , inFile, outFile, sitesFile, lineBase] = process.argv;
const src = fs.readFileSync(inFile, "utf8");
const ast = acorn.parse(src, { ecmaVersion: "latest", locations: true });
const ALLOC_CALLS = new Set(["map", "filter", "slice", "concat", "split", "keys", "values", "entries", "from", "of", "flat", "flatMap", "subarray", "bind", "exec", "match", "matchAll"]);
const edits = [], sites = [];
const add = (node, kind, stmt) => {
  const id = sites.length; sites.push({ kind, line: node.loc.start.line + (+lineBase || 0) });
  if (stmt) edits.push([stmt, `__A(${id},0);`, 1, Infinity]);
  else { edits.push([node.start, `__A(${id},`, 1, node.end]); edits.push([node.end, ")", 0, node.start]); }
};
const methodVals = new Set();
walk.full(ast, (n) => { if ((n.type === "Property" && (n.method || n.kind !== "init")) || n.type === "MethodDefinition") methodVals.add(n.value); });
walk.ancestor(ast, {
  ObjectExpression(n) { add(n, "object"); },
  ArrayExpression(n) { add(n, "array"); },
  NewExpression(n) { add(n, "new " + (n.callee.name || "?")); },
  FunctionExpression(n) { if (!methodVals.has(n)) add(n, "closure"); },
  ArrowFunctionExpression(n) { add(n, "closure"); },
  FunctionDeclaration(n, st, anc) {
    const parent = anc.slice(0, -1).reverse().find((a) => a.type.includes("Function"));
    if (parent && parent.body.type === "BlockStatement" && anc.length > 3) add(n, "closure(decl)", parent.body.start + 1);
  },
  ForOfStatement(n) {
    add(n.right, "for-of iterator");
    const id = sites.length; sites.push({ kind: "for-of step result", line: n.loc.start.line + (+lineBase || 0) });
    if (n.body.type === "BlockStatement") edits.push([n.body.start + 1, `__A(${id},0);`, 1, Infinity]);
    else { edits.push([n.body.start, `{__A(${id},0);`, 1, Infinity]); edits.push([n.body.end, "}", 0, -1]); }
  },
  ArrayPattern(n) { const id = sites.length; sites.push({ kind: "array destructure", line: n.loc.start.line + (+lineBase || 0) }); },
  SpreadElement(n) { add(n.argument, "spread iterator"); },
  CallExpression(n) { const c = n.callee; if (c.type === "MemberExpression" && !c.computed && ALLOC_CALLS.has(c.property.name)) add(n, "call ." + c.property.name); },
});
edits.sort((a, b) => a[0] - b[0] || a[2] - b[2] || b[3] - a[3]);
let out = "", pos = 0;
// Opening edits at the same offset must nest outer-first: order by node size desc is implied by walk order; keep stable.
for (const [p, s] of edits) { out += src.slice(pos, p) + s; pos = p; }
out += src.slice(pos);
fs.writeFileSync(outFile, out);
fs.writeFileSync(sitesFile, JSON.stringify(sites));
