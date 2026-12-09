#!/usr/bin/env python3
"""Compare the answers of the browser's built-in SPARQL engine (tools/portfolio-sparql.ts output,
sparql.json) with rdflib on the same data (the Turtle of WebSparql.foafSample, read from
labs/demos/foafnaut/WebSparql.lean), for portfolio page 3b
(https://github.com/danbri/factoidal-core/issues/1570).

    portfolio-sparql-check.py SPARQL_JSON   -> prints JSON: per query, rows, equal or not

Rows are compared as multisets (the order of rows is not compared), each term written in the
short form of the engine's answer: a plain literal as "text", a number as its lexical form, an
IRI with the prefixes ex: and foaf: or in angle brackets.
"""
import collections, json, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def foaf_sample():
    src = (ROOT / "labs/demos/foafnaut/WebSparql.lean").read_text()
    body = src[src.index("def foafSample : String :="):src.index("def foafBase")]
    parts = re.findall(r'"((?:[^"\\]|\\.)*)"', body)
    return "".join(json.loads('"' + p + '"') for p in parts)


def short(term):
    from rdflib import Literal, URIRef
    if term is None:
        return None
    if isinstance(term, URIRef):
        s = str(term)
        for ns, p in (("https://example.org/friends/", "ex:"), ("http://xmlns.com/foaf/0.1/", "foaf:")):
            if s.startswith(ns):
                return p + s[len(ns):]
        return "<" + s + ">"
    if isinstance(term, Literal):
        if term.datatype is None and term.language is None:
            return '"' + str(term) + '"'
        if str(term.datatype).endswith("#integer"):
            return str(term)
        return '"' + str(term) + '"^^<' + str(term.datatype) + ">"
    return str(term)


def main():
    import rdflib
    data = json.load(open(sys.argv[1]))
    g = rdflib.Graph()
    g.parse(data=foaf_sample(), format="turtle")
    out = []
    for ex in data["examples"]:
        res = g.query(ex["query"])
        vars_ = ex["vars"]
        ref = [tuple(short(row[v]) if v in row.labels else None for v in vars_) for row in res]
        ours = [tuple(r.get(v) for v in vars_) for r in ex["rows"]]
        same = collections.Counter(ref) == collections.Counter(ours) and len(ours) == ex["rowCount"]
        out.append({"name": ex["name"], "rows": len(ours), "rdflib_rows": len(ref), "same": same,
                    **({} if same else {"ours": ours, "rdflib": ref})})
    print(json.dumps({"triples": len(g), "rdflib": rdflib.__version__, "queries": out}, indent=1))


if __name__ == "__main__":
    main()
