#!/usr/bin/env python3
"""Generate formal/lean4/L4Factoidal/Intl/TagData.lean from the vendored CLDR files
(third_party/cldr-49/common): the alias tables of supplementalMetadata.xml (language, script,
territory, variant, subdivision), likelySubtags.xml, and the preferred values of the -u-
extension types of common/bcp47/*.xml. Each table is one string of sorted lines "key\\tvalue";
Lean finds a key by binary search over the string (Intl/Tag.lean), so nothing is built when
the module is loaded.

Usage: tools/intl/gen-tag-data.py [CLDR_COMMON_DIR] [OUT]
"""
import os, sys, xml.etree.ElementTree as ET

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
src = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "third_party/cldr-49/common")
out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(ROOT, "formal/lean4/L4Factoidal/Intl/TagData.lean")

meta = ET.parse(os.path.join(src, "supplemental/supplementalMetadata.xml")).getroot()
def aliases(tag):
    rows = {}
    for e in meta.iter(tag):
        rows[e.get("type").replace("_", "-").lower()] = e.get("replacement").replace("_", "-")
    return rows
tables = {
    "languageAliases": aliases("languageAlias"),
    "scriptAliases": {k: v for k, v in aliases("scriptAlias").items()},
    "territoryAliases": aliases("territoryAlias"),
    "variantAliases": aliases("variantAlias"),
    "subdivisionAliases": aliases("subdivisionAlias"),
}
likely = ET.parse(os.path.join(src, "supplemental/likelySubtags.xml")).getroot()
tables["likelySubtags"] = {e.get("from").replace("_", "-").lower(): e.get("to").replace("_", "-") for e in likely.iter("likelySubtag")}
# -u- and -t- types: key:type -> preferred (deprecated types and the alias names of a type)
types = {}
keys = []
for fn in sorted(os.listdir(os.path.join(src, "bcp47"))):
    if not fn.endswith(".xml"):
        continue
    r = ET.parse(os.path.join(src, "bcp47", fn)).getroot()
    for k in r.iter("key"):
        ext = k.get("extension", "u")
        name = k.get("name")
        keys.append(f"{ext}-{name}")
        for t in k.iter("type"):
            tn = t.get("name")
            if t.get("preferred"):
                types[f"{ext}-{name}:{tn}"] = t.get("preferred")
            # the alias names of a type that is current (a deprecated type's alias names its
            # preferred value, the other way round)
            for a in ([] if t.get("deprecated") == "true" else (t.get("alias") or "").split()):
                if a != tn and f"{ext}-{name}:{a}" not in types:
                    types[f"{ext}-{name}:{a.lower()}"] = tn
tables["typeAliases"] = types
tables["extensionKeys"] = {k: "" for k in keys}

# Locale info by region (Intl.Locale-info): preferred calendars, hour cycles, week data
sup = ET.parse(os.path.join(src, "supplemental/supplementalData.xml")).getroot()
def regions_of(e, attr="territories"):
    return (e.get(attr) or "").split()
info = {}
def put(region, field, value):
    info.setdefault(region, {})[field] = value
CAL = {"gregorian": "gregory", "ethiopic-amete-alem": "ethioaa"}
for e in sup.iter("calendarPreference"):
    for r in regions_of(e):
        put(r, "ca", " ".join(CAL.get(c, c) for c in e.get("ordering").split()))
HC = {"h": "h12", "H": "h23", "K": "h11", "k": "h24"}
for e in sup.iter("hours"):
    pref = HC.get(e.get("preferred")[0])
    allowed = []
    for x in e.get("allowed").split():
        v = HC.get(x[0])
        if v and v not in allowed:
            allowed.append(v)
    order = [pref] + [x for x in allowed if x != pref]
    for r in regions_of(e, "regions"):
        if "_" in r:
            continue
        put(r, "hc", " ".join(order))
DAYS = {"mon": 1, "tue": 2, "wed": 3, "thu": 4, "fri": 5, "sat": 6, "sun": 7}
for e in sup.iter("firstDay"):
    if e.get("alt"):
        continue
    for r in regions_of(e):
        put(r, "fd", str(DAYS[e.get("day")]))
for tag, f in (("weekendStart", "ws"), ("weekendEnd", "we")):
    for e in sup.iter(tag):
        for r in regions_of(e):
            put(r, f, str(DAYS[e.get("day")]))
for e in sup.iter("minDays"):
    for r in regions_of(e):
        put(r, "md", e.get("count"))
tables["regionInfo"] = {r.lower(): ";".join(f"{k}={v}" for k, v in sorted(d.items())) for r, d in info.items()}
# right-to-left scripts (scriptMetadata.txt, column 6 "RTL")
rtl = {}
for line in open(os.path.join(src, "properties/scriptMetadata.txt"), encoding="utf-8"):
    if line.startswith("#") or ";" not in line:
        continue
    cols = [c.strip() for c in line.split(";")]
    if len(cols) > 6 and cols[6] in ("YES", "NO"):
        rtl[cols[0].lower()] = "rtl" if cols[6] == "YES" else "ltr"
tables["scriptDirections"] = rtl
# time zones by region: the IANA name of each bcp47 zone whose id starts with the region
zones = {}
tzx = ET.parse(os.path.join(src, "bcp47/timezone.xml")).getroot()
for t in tzx.iter("type"):
    if t.get("deprecated") == "true" or not t.get("alias"):
        continue
    name = t.get("name")
    if len(name) < 3 or not name[:2].isalpha():
        continue
    zones.setdefault(name[:2], []).append(t.get("alias").split()[0])
tables["regionZones"] = {r: " ".join(sorted(z)) for r, z in zones.items()}

def lean_string(rows):
    lines = sorted(f"{k}\t{v}" for k, v in rows.items())
    body = "\n".join(lines)
    assert '"' not in body and "\\" not in body
    return '"' + body + '"'

with open(out, "w") as f:
    f.write("/-!\n# CLDR 49 tables for language tags (generated by tools/intl/gen-tag-data.py)\n\n")
    f.write("Source: Unicode CLDR 49, common/supplemental/supplementalMetadata.xml, likelySubtags.xml and\n")
    f.write("common/bcp47/*.xml (third_party/cldr-49, Unicode License v3). Each table is sorted lines\n")
    f.write("`key\\tvalue`; `Intl.Tag.lookup` finds a key by binary search. Do not edit by hand.\n-/\n\n")
    f.write("namespace L4Factoidal.Intl.TagData\n\n")
    for name, rows in tables.items():
        f.write(f"/-- {len(rows)} rows. -/\ndef {name} : String :=\n  {lean_string(rows)}\n\n")
    f.write("end L4Factoidal.Intl.TagData\n")
print(out, {k: len(v) for k, v in tables.items()}, os.path.getsize(out))
