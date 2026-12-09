//! sophia-oracle: runs Sophia 0.10.0 on W3C test files, as a test oracle for
//! the Lean engine (https://github.com/danbri/factoidal-core/issues/1563).
//!
//! This program is never linked into a Factoidal artifact. It reads each
//! manifest from disk, runs the Sophia parser, serialiser or canonicaliser on
//! the action file, and writes one JSON line per test on standard output.
//! It does not decide pass or fail: `tools/sophia-differential.py` joins its
//! lines with the Lean outcome and the expected outcome.
//!
//! Usage:
//!   sophia-oracle run <out-dir> <manifest.ttl>...
//!   sophia-oracle iso <a.nq> <b.nq>     exit 0 isomorphic, 1 not, 2 error
//!
//! The manifest reader uses Sophia's own Turtle parser. The join checks that
//! the set of test names per manifest equals the set that the Lean runner
//! (`l4w3c`) reads from the same manifest, so a reader defect on either side
//! is an error, not a silent skip.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufReader, Write};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};

use serde_json::{json, Value};
use sophia::api::dataset::MutableDataset;
use sophia::api::graph::Graph;
use sophia::api::ns::rdf;
use sophia::api::parser::{QuadParser, TripleParser};
use sophia::api::prelude::*;
use sophia::api::serializer::{QuadSerializer, Stringifier};
use sophia::api::term::{SimpleTerm, Term};
use sophia::api::version::Version;
use sophia::c14n::rdfc10;
use sophia::inmem::dataset::LightDataset;
use sophia::inmem::graph::LightGraph;
use sophia::iri::resolve::BaseIriRef;
use sophia::iri::Iri;
use sophia::turtle::parser::{nq::NQuadsParser, nt::NTriplesParser, trig::TriGParser, turtle::TurtleParser};
use sophia::turtle::serializer::nq::NQuadsSerializer;
use sophia::xml::parser::RdfXmlParser;

const MF: &str = "http://www.w3.org/2001/sw/DataAccess/tests/test-manifest#";
const RDFT: &str = "http://www.w3.org/ns/rdftest#";
const RDFC: &str = "https://w3c.github.io/rdf-canon/tests/vocab#";

fn file_iri(p: &Path) -> String {
    let abs = fs::canonicalize(p).expect("canonical path");
    format!("file://{}", abs.display())
}

fn iri_to_path(iri: &str) -> Option<PathBuf> {
    iri.strip_prefix("file://").map(PathBuf::from)
}

fn local(iri: &str) -> String {
    match iri.rfind(['#', '/']) {
        Some(i) => iri[i + 1..].to_string(),
        None => iri.to_string(),
    }
}

struct Manifest {
    g: LightGraph,
}

impl Manifest {
    fn load(path: &Path) -> Result<Manifest, String> {
        let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let base = BaseIriRef::new(file_iri(path).into_boxed_str()).map_err(|e| e.to_string())?;
        let parser = TurtleParser::new().with_base(Some(base));
        let g: LightGraph = parser
            .parse_str(&text)
            .collect_triples()
            .map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(Manifest { g })
    }

    fn objects(&self, s: &SimpleTerm, p: &str) -> Vec<SimpleTerm<'static>> {
        let p = Iri::new_unchecked(p.to_string());
        self.g
            .triples_matching([s], [&p], Any)
            .filter_map(Result::ok)
            .map(|t| t.o().into_term::<SimpleTerm<'static>>())
            .collect()
    }

    fn one(&self, s: &SimpleTerm, p: &str) -> Option<SimpleTerm<'static>> {
        self.objects(s, p).into_iter().next()
    }

    fn list(&self, head: &SimpleTerm) -> Vec<SimpleTerm<'static>> {
        let mut out = Vec::new();
        let mut cur = head.clone().into_term::<SimpleTerm<'static>>();
        let nil = rdf::nil.iri().unwrap().as_str().to_string();
        loop {
            if cur.iri().map(|i| i.as_str() == nil).unwrap_or(false) {
                break;
            }
            match self.one(&cur, rdf::first.iri().unwrap().as_str()) {
                Some(f) => out.push(f),
                None => break,
            }
            match self.one(&cur, rdf::rest.iri().unwrap().as_str()) {
                Some(r) => cur = r,
                None => break,
            }
        }
        out
    }

    /// The manifest node: the subject of mf:entries or mf:include.
    fn roots(&self) -> Vec<SimpleTerm<'static>> {
        let mut set = BTreeSet::new();
        let mut out = Vec::new();
        for p in ["entries", "include"] {
            let p = Iri::new_unchecked(format!("{MF}{p}"));
            for t in self.g.triples_matching(Any, [&p], Any).filter_map(Result::ok) {
                let s = t.s().into_term::<SimpleTerm<'static>>();
                if set.insert(format!("{s:?}")) {
                    out.push(s);
                }
            }
        }
        out
    }
}

fn lit_str(t: &SimpleTerm) -> Option<String> {
    t.lexical_form().map(|l| l.to_string())
}

fn iri_str(t: &SimpleTerm) -> Option<String> {
    t.iri().map(|i| i.as_str().to_string())
}

#[derive(Clone, Copy)]
enum Syntax {
    NTriples,
    NQuads,
    Turtle,
    TriG,
    RdfXml,
}

fn syntax_of(ty: &str) -> Option<Syntax> {
    let l = local(ty);
    if l.starts_with("TestNTriples") {
        Some(Syntax::NTriples)
    } else if l.starts_with("TestNQuads") {
        Some(Syntax::NQuads)
    } else if l.starts_with("TestTurtle") {
        Some(Syntax::Turtle)
    } else if l.starts_with("TestTrig") {
        Some(Syntax::TriG)
    } else if l.starts_with("TestXML") {
        Some(Syntax::RdfXml)
    } else {
        None
    }
}

fn parse_dataset(sx: Syntax, text: &str, base: &str, version: Version) -> Result<LightDataset, String> {
    let b = || BaseIriRef::new(base.to_string().into_boxed_str()).map_err(|e| format!("bad base IRI: {e}"));
    match sx {
        Syntax::NTriples => {
            let g: LightGraph = NTriplesParser::new()
                .with_version(version)
                .parse_str(text)
                .collect_triples()
                .map_err(|e| e.to_string())?;
            graph_to_dataset(&g)
        }
        Syntax::NQuads => NQuadsParser::new()
            .with_version(version)
            .parse_str(text)
            .collect_quads()
            .map_err(|e| e.to_string()),
        Syntax::Turtle => {
            let g: LightGraph = TurtleParser::new()
                .with_base(Some(b()?))
                .with_version(version)
                .parse_str(text)
                .collect_triples()
                .map_err(|e| e.to_string())?;
            graph_to_dataset(&g)
        }
        Syntax::TriG => TriGParser::new()
            .with_base(Some(b()?))
            .with_version(version)
            .parse_str(text)
            .collect_quads()
            .map_err(|e| e.to_string()),
        Syntax::RdfXml => {
            let p = RdfXmlParser {
                base: Some(Iri::new(base.to_string()).map_err(|e| e.to_string())?),
            };
            let g: LightGraph = p
                .parse(BufReader::new(text.as_bytes()))
                .collect_triples()
                .map_err(|e| e.to_string())?;
            graph_to_dataset(&g)
        }
    }
}

fn graph_to_dataset(g: &LightGraph) -> Result<LightDataset, String> {
    let mut d = LightDataset::new();
    for t in g.triples() {
        let t = t.map_err(|e| e.to_string())?;
        d.insert(t.s(), t.p(), t.o(), None::<&SimpleTerm>).map_err(|e| e.to_string())?;
    }
    Ok(d)
}

fn to_nquads(d: &LightDataset) -> Result<String, String> {
    let mut s = NQuadsSerializer::new_stringifier();
    s.serialize_dataset(d).map_err(|e| e.to_string())?;
    Ok(s.as_str().to_string())
}

fn guarded<T>(f: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(r) => r,
        Err(p) => {
            let msg = p
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_else(|| "panic".into());
            Err(format!("PANIC: {msg}"))
        }
    }
}

struct Runner {
    out_dir: PathBuf,
    repo_root: PathBuf,
    seen_manifests: BTreeSet<PathBuf>,
    counter: usize,
}

impl Runner {
    fn rel(&self, p: &Path) -> String {
        let abs = fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
        abs.strip_prefix(&self.repo_root)
            .map(|r| r.display().to_string())
            .unwrap_or_else(|_| abs.display().to_string())
    }

    fn write_out(&mut self, ext: &str, body: &str) -> String {
        self.counter += 1;
        let p = self.out_dir.join(format!("{:05}.{ext}", self.counter));
        fs::write(&p, body).expect("write output");
        self.rel(&p)
    }

    fn run_manifest(&mut self, path: &Path, emit: &mut dyn FnMut(Value)) -> Result<(), String> {
        let canon = fs::canonicalize(path).map_err(|e| format!("{}: {e}", path.display()))?;
        if !self.seen_manifests.insert(canon.clone()) {
            return Ok(());
        }
        let m = Manifest::load(&canon)?;
        let mrel = self.rel(&canon);
        let version = if mrel.contains("/rdf12/") { Version::Rdf12 } else { Version::Rdf11 };
        for root in m.roots() {
            if let Some(inc) = m.one(&root, &format!("{MF}include")) {
                for i in m.list(&inc) {
                    let ip = iri_str(&i).and_then(|s| iri_to_path(&s)).ok_or("include is not a file IRI")?;
                    self.run_manifest(&ip, emit)?;
                }
            }
            let assumed = m.one(&root, &format!("{MF}assumedTestBase")).and_then(|t| iri_str(&t));
            let Some(entries) = m.one(&root, &format!("{MF}entries")) else { continue };
            for e in m.list(&entries) {
                let test = iri_str(&e).unwrap_or_else(|| format!("{e:?}"));
                let name = m.one(&e, &format!("{MF}name")).and_then(|t| lit_str(&t)).unwrap_or_else(|| local(&test));
                let ty = m.one(&e, &rdf::type_.iri().unwrap().as_str().to_string()).and_then(|t| iri_str(&t)).unwrap_or_default();
                let action = m.one(&e, &format!("{MF}action")).and_then(|t| iri_str(&t));
                let result = m.one(&e, &format!("{MF}result")).and_then(|t| iri_str(&t));
                let hash = m.one(&e, &format!("{RDFC}hashAlgorithm")).and_then(|t| lit_str(&t));
                let mut line = json!({
                    "manifest": mrel, "test": test, "name": name, "type": local(&ty),
                    "version": match version { Version::Rdf11 => "1.1", _ => "1.2" },
                });
                let action_path = action.as_deref().and_then(iri_to_path);
                if let Some(ap) = &action_path {
                    line["action"] = json!(self.rel(ap));
                }
                if let Some(rp) = result.as_deref().and_then(iri_to_path) {
                    line["result"] = json!(self.rel(&rp));
                }
                if let Some(h) = &hash {
                    line["hashAlgorithm"] = json!(h);
                }
                let sophia = if ty.starts_with(RDFT) {
                    self.rdf_test(&ty, action_path.as_deref(), assumed.as_deref(), &canon, version, &mut line)
                } else if ty.starts_with(RDFC) {
                    self.rdfc_test(&ty, action_path.as_deref(), hash.as_deref())
                } else {
                    json!({"outcome": "unsupported", "message": "test type not handled by the oracle"})
                };
                line["sophia"] = sophia;
                emit(line);
            }
        }
        Ok(())
    }

    fn rdf_test(&mut self, ty: &str, action: Option<&Path>, assumed: Option<&str>, manifest: &Path,
                version: Version, line: &mut Value) -> Value {
        let l = local(ty);
        if l.contains("Entailment") || l.contains("Semantics") {
            return json!({"outcome": "unsupported", "message": "entailment tests are not run on Sophia"});
        }
        let Some(sx) = syntax_of(ty) else {
            return json!({"outcome": "unsupported", "message": "unknown rdft test type"});
        };
        let Some(ap) = action else { return json!({"outcome": "error", "message": "no action"}) };
        let fname = ap.strip_prefix(manifest.parent().unwrap()).map(|p| p.display().to_string())
            .unwrap_or_else(|_| ap.file_name().unwrap().to_string_lossy().into());
        let base = match assumed {
            Some(b) => format!("{b}{fname}"),
            None => file_iri(ap),
        };
        line["base"] = json!(base);
        line["syntax"] = json!(match sx {
            Syntax::NTriples => "ntriples", Syntax::NQuads => "nquads", Syntax::Turtle => "turtle",
            Syntax::TriG => "trig", Syntax::RdfXml => "rdfxml" });
        let text = match fs::read(ap) {
            Ok(b) => match String::from_utf8(b) {
                Ok(s) => s,
                Err(_) => return json!({"outcome": "rejected", "message": "input is not UTF-8"}),
            },
            Err(e) => return json!({"outcome": "error", "message": e.to_string()}),
        };
        // C14N tests check the canonical form of RDF 1.2 N-Triples and N-Quads.
        // Sophia's streaming writers do not claim that form; its RDFC-1.0
        // writer writes canonical N-Quads terms (it relabels blank nodes, which
        // the join allows for), so that writer gives Sophia's answer here.
        let c14n = l.contains("C14N");
        let r = guarded(|| {
            let d = parse_dataset(sx, &text, &base, version)?;
            if c14n {
                let mut buf = Vec::new();
                rdfc10::normalize(&d, &mut buf).map_err(|e| format!("rdfc10 writer: {e}"))?;
                String::from_utf8(buf).map_err(|e| e.to_string())
            } else {
                to_nquads(&d)
            }
        });
        if c14n {
            line["sophia_writer"] = json!("rdfc10::normalize");
        }
        match r {
            Ok(nq) => {
                let out = self.write_out("nq", &nq);
                json!({"outcome": "parsed", "output": out})
            }
            Err(m) if m.starts_with("PANIC") => json!({"outcome": "error", "message": m}),
            // RDFC-1.0 has no rule for triple terms; Sophia's canonical writer
            // refuses them, so Sophia gives no answer for that C14N test.
            Err(m) if c14n && m.starts_with("rdfc10 writer: Unsupported") => {
                json!({"outcome": "unsupported", "message": m})
            }
            Err(m) => json!({"outcome": "rejected", "message": m}),
        }
    }

    fn rdfc_test(&mut self, ty: &str, action: Option<&Path>, hash: Option<&str>) -> Value {
        let Some(ap) = action else { return json!({"outcome": "error", "message": "no action"}) };
        let text = match fs::read_to_string(ap) {
            Ok(s) => s,
            Err(e) => return json!({"outcome": "error", "message": e.to_string()}),
        };
        let kind = local(ty);
        let sha384 = hash.map(|h| h.eq_ignore_ascii_case("SHA384")).unwrap_or(false);
        let r = guarded(|| {
            let d: LightDataset = NQuadsParser::new()
                .with_preserve_bn_labels(true)
                .parse_str(&text)
                .collect_quads()
                .map_err(|e| e.to_string())?;
            if kind == "RDFC10MapTest" {
                let map = if sha384 { rdfc10::relabel_sha384(&d) } else { rdfc10::relabel(&d) }
                    .map_err(|e| e.to_string())?
                    .1;
                let obj: BTreeMap<String, String> =
                    map.iter().map(|(k, v)| (k.to_string(), v.as_str().to_string())).collect();
                Ok(("json", serde_json::to_string(&obj).unwrap()))
            } else {
                let mut buf = Vec::new();
                if sha384 { rdfc10::normalize_sha384(&d, &mut buf) } else { rdfc10::normalize(&d, &mut buf) }
                    .map_err(|e| e.to_string())?;
                Ok(("nq", String::from_utf8(buf).map_err(|e| e.to_string())?))
            }
        });
        match r {
            Ok((ext, body)) => {
                let out = self.write_out(ext, &body);
                json!({"outcome": "parsed", "output": out})
            }
            Err(m) if m.starts_with("PANIC") => json!({"outcome": "error", "message": m}),
            Err(m) => json!({"outcome": "rejected", "message": m}),
        }
    }
}

fn load_nq(p: &str) -> Result<LightDataset, String> {
    let text = fs::read_to_string(p).map_err(|e| format!("{p}: {e}"))?;
    NQuadsParser::new().parse_str(&text).collect_quads().map_err(|e| format!("{p}: {e}"))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("iso") if args.len() == 4 => {
            let r = guarded(|| {
                let a = load_nq(&args[2])?;
                let b = load_nq(&args[3])?;
                sophia::isomorphism::isomorphic_datasets(&a, &b).map_err(|e| e.to_string())
            });
            match r {
                Ok(true) => std::process::exit(0),
                Ok(false) => std::process::exit(1),
                Err(m) => {
                    eprintln!("sophia-oracle iso: {m}");
                    std::process::exit(2)
                }
            }
        }
        Some("run") if args.len() >= 4 => {
            let out_dir = PathBuf::from(&args[2]);
            fs::create_dir_all(&out_dir).expect("out dir");
            let repo_root = fs::canonicalize(std::env::var("FACTOIDAL_ROOT").unwrap_or_else(|_| ".".into())).unwrap();
            let mut r = Runner { out_dir, repo_root, seen_manifests: BTreeSet::new(), counter: 0 };
            let stdout = std::io::stdout();
            let mut lock = stdout.lock();
            let mut emit = |v: Value| {
                writeln!(lock, "{v}").expect("stdout");
            };
            let mut rc = 0;
            for m in &args[3..] {
                if let Err(e) = r.run_manifest(Path::new(m), &mut emit) {
                    eprintln!("sophia-oracle: {e}");
                    rc = 2;
                }
            }
            std::process::exit(rc);
        }
        _ => {
            eprintln!("usage: sophia-oracle run <out-dir> <manifest.ttl>...\n       sophia-oracle iso <a.nq> <b.nq>");
            std::process::exit(2);
        }
    }
}

