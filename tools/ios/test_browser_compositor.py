#!/usr/bin/env python3
"""Independent browser plain/composite references and isolated call measurements.

See browser-compositor-contract.md. Importing this module, --help, and mode=plan never load an engine.
Only explicit baseline mode accepts the verified legacy native-link fallback.
"""
from __future__ import annotations

import argparse
import copy
import ctypes
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import resource
import shutil
import statistics
import struct
import subprocess
import sys
import time
import traceback
from datetime import datetime, timezone


HERE = Path(__file__).resolve().parent
BASELINE_SHA = "542c315d99d712569a4d2103dce999026d59ee46b63a4ae41d5cefb7d8beb4ab"
POINTS = (400, 300)
SCALES = (1, 2)
ACTIVE_RECEIPT = {}
STAGES = [
    {"name": "initial", "ms": 0},
    {"name": "repeat", "ms": 0},
    {"name": "moving", "ms": 256},
    {"name": "loading-b", "ms": 256, "loading": True},
    {"name": "loading-a", "ms": 256, "loading": None},
    {"name": "scroll-b", "ms": 512, "wheel": -80},
    {"name": "scroll-repeat", "ms": 512},
    {"name": "scroll-a", "ms": 512, "wheel": 80},
    {"name": "find", "ms": 768, "find": {"query": "Moving", "current": 0}},
    {"name": "selection", "ms": 768, "selection": "all"},
    {"name": "splash", "ms": 768, "splash": {"ms": 100, "reduce": False}},
    {"name": "marks-clear", "ms": 1024},
    {"name": "end", "ms": 2048},
    {"name": "end-repeat", "ms": 2048},
]
PHONE_STAGES = [
    {"name": name, "ms": ms}
    for name, ms in [("initial", 0), ("repeat", 0), ("moving", 256),
                     ("middle", 512), ("later", 1024), ("end", 2048),
                     ("end-repeat", 2048)]
]
SVG_STAGES = [stage for stage in STAGES if stage["name"] not in {"find", "selection"}]
META_FIELDS = (
    "width", "height", "webRender", "scrollPosition", "nativeAnimation",
    "compositorNextMs", "nativeSplash", "nextZoomUnit", "diagnostics",
    "wantsSerif", "wantsMono",
)


def utc():
    return datetime.now(timezone.utc).isoformat()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def cases(repo):
    return [
        {"id": "html-transform", "file": HERE / "fixtures/browser-transform.html",
         "url": "https://example.test/browser-transform.html", "shell": True,
         "animated": True, "layerEligible": False, "hrefs": ["/moving", "/next"]},
        {"id": "mixed-html-svg", "file": HERE / "fixtures/browser-mixed.html",
         "url": "https://example.test/browser-mixed.html", "shell": True,
         "animated": True, "layerEligible": True, "hrefs": ["/next"]},
        {"id": "standalone-svg", "file": HERE / "fixtures/browser-standalone.svg",
         "url": "https://example.test/browser-standalone.svg", "shell": True,
         "animated": True, "layerEligible": True, "svg": True, "hrefs": []},
        {"id": "phone-no-shell", "file": repo / "tools/ios/fixtures/layers-content-key.html",
         "url": "about:blank", "shell": False, "animated": True, "layerEligible": True, "phone": True},
        {"id": "static-html", "file": HERE / "fixtures/browser-static.html",
         "url": "https://example.test/browser-static.html", "shell": True,
         "animated": False, "layerEligible": False, "hrefs": ["/next"]},
    ]


def command(args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def runtime_environment():
    return {name: os.environ.get(name) for name in (
        "FOAFNAUT_LEAN_THREADS", "FOAFNAUT_AUDIO_SINK", "LEAN_NUM_THREADS",
        "LEAN_STACK_SIZE_KB", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS",
        "MKL_NUM_THREADS", "MALLOC_ARENA_MAX",
    )}


def host_state():
    cpus = Path("/proc/cpuinfo").read_text() if Path("/proc/cpuinfo").exists() else ""
    models = sorted({line.split(":", 1)[1].strip() for line in cpus.splitlines()
                     if line.startswith("model name")})
    return {"at": utc(), "platform": platform.platform(), "python": sys.version,
            "cpuModels": models, "logicalCpuCount": os.cpu_count(),
            "runtimeEnvironment": runtime_environment(),
            "loadAverage": list(os.getloadavg()),
            "processCpuSnapshot": command(["ps", "-eo", "pid,comm,pcpu,pmem", "--sort=-pcpu"]).splitlines()[:16],
            "procStat": Path("/proc/stat").read_text().splitlines()[:1]}


def plan(repo, quick=False, case_id=None, selected_scale=None):
    rows = []
    for case in cases(repo):
        if case_id is not None and case["id"] != case_id:
            continue
        stages = PHONE_STAGES if case.get("phone") else SVG_STAGES if case.get("svg") else STAGES
        rows.append({**{k: v for k, v in case.items() if k != "file"},
                     "file": str(case["file"]), "sha256": file_sha(case["file"]),
                     "correctnessStages": stages[:3] if quick else stages})
    scales = [selected_scale] if selected_scale is not None else [1] if quick else list(SCALES)
    pair_count = sum(len(row["correctnessStages"]) for row in rows) * len(scales)
    return {"format": "ordinary-browser-compositor-plan-v1", "points": POINTS,
            "scales": scales, "quickSubset": quick, "cases": rows,
            "correctnessFramePairs": pair_count,
            "selectedCase": case_id, "selectedScale": selected_scale,
            "additionalEligibilityRenderCalls": sum(row["shell"] and row["animated"] for row in rows) * 2 * len(scales),
            "unsupportedSourceDiagnosticCalls": len(scales) if any(row.get("svg") for row in rows) else 0,
            "unsupportedSource": {"path": str(HERE / "fixtures/browser-standalone-link-unsupported.svg"),
                                  "sha256": file_sha(HERE / "fixtures/browser-standalone-link-unsupported.svg")},
            "resourceProtocol": {"nativePoolEnvironment": {"FOAFNAUT_LEAN_THREADS": "2"},
                                 "addressSpaceBytes": 8 * 1024**3,
                                 "note": "LEAN_NUM_THREADS and LEAN_STACK_SIZE_KB do not configure the loaded native library pool or stack."},
            "timing": {"runsPerEngine": 5, "framesPerMode": 33, "stepMs": 16,
                       "modes": ["plain", "composite"], "renderCallsPerRun": 660,
                       "renderCallsPerEngine": 3300, "pairedRenderCalls": 6600,
                       "selectedRenderCalls": len(rows) * len(scales) * 2 * 33,
                       "browserMutationFrames": {"8": "loading-b", "16": "loading-a", "24": "wheel-minus-80"}},
            "pixelGate": {"above64": 0, "fractionAbove8Maximum": 0.01, "missingRasters": 0},
            "repoCommit": command(["git", "rev-parse", "HEAD"], repo),
            "workingTree": command(["git", "status", "--short"], repo).splitlines(),
            "sourceHashes": {str(Path(__file__).resolve()): file_sha(__file__),
                             str(HERE / "browser-compositor-contract.md"): file_sha(HERE / "browser-compositor-contract.md"),
                             str(repo / "tools/ios/replay-frame-loop.py"): file_sha(repo / "tools/ios/replay-frame-loop.py")}}


def engine_identity(path, baseline):
    path = path.resolve(strict=True)
    digest = file_sha(path)
    if baseline and digest != BASELINE_SHA:
        raise ValueError("baseline mode is restricted to the verified 7843 engine SHA-256")
    witness_path = path.parent / "source-witness.json"
    witness = json.loads(witness_path.read_text())
    matching = [(key, value) for key, value in witness["engines"].items() if Path(key).name == path.name]
    require(len(matching) == 1, "source witness has no unique matching library basename")
    engine_key, engine_record = matching[0]
    expected = engine_record.get("sha256") if isinstance(engine_record, dict) else engine_record
    if expected != digest:
        raise ValueError("engine hash disagrees with its adjacent source witness")
    fonts_path = path.parent / "fonts-receipt.json"
    fonts = json.loads(fonts_path.read_text())["fonts"]
    for font in fonts:
        if file_sha(path.parent / "fonts" / font["path"]) != font["sha256"]:
            raise ValueError("adjacent package font hash mismatch: " + font["path"])
    return {"path": str(path), "sha256": digest, "bytes": path.stat().st_size,
            "baselineMode": baseline, "sourceCommit": witness["commit"], "witnessEngineKey": engine_key,
            "sourceWitnessSha256": file_sha(witness_path), "fonts": fonts,
            "fontReceiptSha256": file_sha(fonts_path)}


def replay_module(repo):
    path = repo / "tools/ios/replay-frame-loop.py"
    spec = importlib.util.spec_from_file_location("browser_compositor_replay", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def section(header, sections, field):
    index = header[field]
    require(isinstance(index, int) and 0 <= index < len(sections), "invalid " + field)
    return sections[index]


def layout_bytes(header, sections):
    require(header.get("webRender", {}).get("layoutSections") is True, "missing binary layout marker")
    fields = header["layout"]
    return section(fields, sections, "section"), section(fields, sections, "strings")


def tiny_header(header):
    return {key: ({"sha256": sha(value.encode()), "bytes": len(value.encode())}
                  if key in {"wgsl", "rasterWgsl", "rasterGroupedWgsl", "compositeWgsl"}
                  and isinstance(value, str) else value) for key, value in header.items()}


class BrowserSession:
    def __init__(self, replay, lib, library_path, case, scale):
        self.replay, self.lib, self.case = replay, lib, case
        self.font_dir = library_path.parent / "fonts"
        self.source = case["file"].read_bytes()
        self.width, self.height = POINTS[0] * scale, POINTS[1] * scale
        self.scale = scale
        self.handle = lib.web_session_new()
        require(self.handle, "web_session_new failed")
        self.events, self.loaded_fonts = [], []
        self.font_plan_key = None
        self.runtime_render, self.commands, self.animated = {}, [], None
        self.script_session, self.clock, self.initial_clock, self.wake = None, 0, 0, None
        self.initialized, self.last_tick = False, -16
        self.token, self.previous_positive, self.scroll = 0, None, 0
        self.shell = None
        self.have, self.shader_version, self.pixels, self.raster_sizes = set(), 0, {}, {}
        try:
            self.startup()
        except Exception:
            self.close()
            raise

    def close(self):
        if self.handle:
            self.lib.web_session_free(self.handle)
            self.handle = None

    def viewport_fields(self):
        return {"zoomUnit": 100 * self.scale, "textScalePercent": 100 * self.scale} if self.scale != 1 else {}

    def prepared(self, request):
        result = copy.deepcopy(request)
        if self.case.get("svg"):
            result["syntax"] = "xml"
            if result.get("op") != "scriptSession":
                result.update(liberal=True, resources=[])
        if result.get("op") not in {"inspect", "defaultInputSessionPlan", "scriptSession"}:
            result.update(self.runtime_render)
        return result

    def query(self, request, document=False, size=None):
        actual = self.prepared(request) if document else copy.deepcopy(request)
        answer, ms = self.replay.query(self.lib, self.handle, self.source if document else b"", actual,
                                       *(size or (self.width, self.height)))
        self.events.append({"request": actual, "document": document, "callMs": ms, "reply": answer})
        require(not isinstance(answer, dict) or not answer.get("error"), "query error: " + repr(answer))
        return answer

    def fonts(self, with_shell):
        key = json.dumps([with_shell, self.scale, self.commands], sort_keys=True)
        if key == self.font_plan_key:
            return
        request = {"op": "bundledFonts", "url": self.case["url"], "commands": self.commands,
                   **self.viewport_fields()}
        if with_shell:
            request["shell"] = self.shell
        answer = self.query(request, document=True)
        require(isinstance(answer, dict) and isinstance(answer.get("fonts"), list), "invalid bundledFonts reply")
        for font in answer["fonts"]:
            relative = Path(font["path"])
            require(len(relative.parts) == 2 and all(x not in {".", ".."} for x in relative.parts)
                    and not relative.is_absolute(), "invalid bundled font path")
            raw = (self.font_dir / relative).read_bytes()
            require(sha(raw) == font["sha256"], "font checksum mismatch")
            family, digest = font["family"].encode(), font["sha256"].encode()
            pointer = self.lib.web_session_font_call_bin(self.handle, raw, len(raw), family, digest, font["mode"])
            require(pointer, "font load returned null")
            try:
                loaded = json.loads(ctypes.string_at(pointer))
            finally:
                self.lib.web_render_free(pointer)
            answer_field = {0: "family", 1: "family", 3: "serif", 4: "mono"}[font["mode"]]
            require(loaded.get(answer_field) == font["family"] and loaded.get("glyphs", 0) > 0,
                    "engine did not load requested font")
            self.loaded_fonts.append({**font, "bytes": len(raw), "reply": loaded})
        self.font_plan_key = key

    def startup(self):
        if self.case["shell"]:
            history = self.query({"op": "historyPush", "history": {"entries": [], "index": 0},
                                  "url": self.case["url"]}, size=(1, 1))
            self.shell = {"address": self.case["url"], "focused": False,
                          "canBack": history["canBack"], "canForward": history["canForward"],
                          "scale": 1, "scroll": 0, "tabs": [{}], "active": 0,
                          "loading": None, "loadFailed": None, "nativeConsole": True, "script": ""}
            focus = self.query({"op": "shellCommitFocus", "url": self.case["url"],
                                "focused": False, "typed": False}, size=(1, 1))
            if focus["focus"] == "address":
                fields = self.query({"op": "shellEdit", "shell": self.shell, "action": "focus",
                                     "text": self.case["url"]}, size=(1, 1))
                self.shell.update(fields)
                self.shell["focused"] = True
        input_only = False
        engine = "bubblepop"
        if not self.case.get("phone"):
            inspected = self.query({"op": "inspect", "url": self.case["url"], **self.viewport_fields()}, document=True)
            request = {"op": "scriptPlan", "setting": "", "host": "native",
                       "scripts": len(inspected.get("scripts", []))}
            if inspected.get("hasForm"):
                request["formInput"] = True
            selected = self.query(request)
            if selected["run"]:
                request["availability"] = self.query({"op": "scriptSession", "action": "info"})
                selected = self.query(request)
            require(isinstance(selected["render"], dict), "missing startup render receipt")
            self.runtime_render = selected["render"]
            if self.shell is not None:
                self.shell["script"] = selected["marker"]
            engine = selected["engine"]
            if not selected["run"]:
                runtime = self.query({"op": "documentRuntimePlan", "url": self.case["url"],
                                      **self.viewport_fields()}, document=True)
                if not runtime["startSession"]:
                    require(not self.case["animated"], "animation fixture did not obtain a runtime session")
                    self.fonts(self.shell is not None)
                    return
                require(runtime["engine"] == "bubblepop" and runtime["inputOnly"] is True
                        and runtime["runPageScripts"] is False, "unexpected CSS runtime plan")
                engine, input_only = runtime["engine"], True
        self.fonts(False)
        layout = {**self.runtime_render, **self.viewport_fields()}
        if self.case.get("svg"):
            layout.update(url=self.case["url"], liberal=True, resources=[], resourceFailures=[], heldImages=[])
        start_request = {"op": "scriptSession", "action": "start", "url": self.case["url"],
                         "resources": [], "engine": engine, "tabTitleHint": True,
                         "width": self.width, "height": self.height, "layout": layout,
                         **self.viewport_fields()}
        if input_only:
            start_request["inputOnly"] = True
        start = self.query(start_request, document=True)
        require(isinstance(start, dict) and start.get("session") is not None, "missing startup session")
        self.script_session = start["session"]
        self.observe(start)
        self.initial_clock = self.clock
        require(self.case["animated"], "static control unexpectedly started a runtime session")

    def observe(self, turn):
        require(isinstance(turn.get("clock"), int) and "nextWake" in turn, "invalid clock/wake receipt")
        require(not turn.get("error") and not turn.get("diagnostics"), "script turn reported diagnostics")
        self.clock, self.wake = turn["clock"], turn["nextWake"]
        if "commands" in turn:
            require(isinstance(turn["commands"], list), "invalid commands")
            self.commands = turn["commands"]
        if "animated" in turn:
            require(isinstance(turn["animated"], list), "invalid animated sample")
            self.animated = turn["animated"]

    def advance(self, elapsed):
        if self.script_session is None:
            return
        for tick in range(self.last_tick + 16, elapsed + 1, 16):
            now = self.initial_clock + tick
            if not self.initialized or (self.wake is not None and now >= self.wake):
                turn = self.query({"op": "scriptSession", "action": "presentation", "session": self.script_session,
                                   "ms": max(0, now - self.clock), "full": False, "compositor": True})
                self.observe(turn)
                self.initialized = True
            self.last_tick = tick

    def request(self, stage, composite, correctness):
        self.advance(stage["ms"])
        if self.shell is not None:
            if "loading" in stage:
                self.shell["loading"] = stage["loading"]
            self.shell["scroll"] = self.scroll
        self.fonts(self.shell is not None)
        request = {"op": "render", "url": self.case["url"], "commands": self.commands,
                   "checks": False, "cpu": correctness and not composite,
                   "nativeAnimation": True, **self.viewport_fields()}
        if self.shell is not None:
            request["layoutSections"] = True
        if stage["name"] == "initial":
            request["diagnostics"] = True
        if self.script_session is not None:
            request["timelineMs"] = self.initial_clock + stage["ms"]
            if self.animated is not None:
                request["animated"] = self.animated
        if self.shell is not None:
            request.update(shell=copy.deepcopy(self.shell), nativeScroll=True, nativeLinkFrame=self.token)
            if "wheel" in stage:
                request["wheelMotion"] = stage["wheel"]
            for key in ("find", "selection", "splash"):
                if key in stage:
                    request[key] = stage[key]
        if composite:
            request.update(compositeLayers=1, compositeHave=sorted(self.have), compositeShaders=self.shader_version,
                           layerLimits={"textureDimension": 8192})
            if correctness:
                request["compositeCpu"] = True
        return self.prepared(request)

    def render(self, request):
        before_wall, before_cpu = time.perf_counter(), time.process_time()
        header, sections, ms = self.replay.render_raw(self.lib, self.handle, self.source, request, self.width, self.height)
        wrapper_cpu = (time.process_time() - before_cpu) * 1000
        wrapper_wall = (time.perf_counter() - before_wall) * 1000
        require(not header.get("error"), "frame error: " + repr(header))
        return header, sections, {"renderMs": ms, "wrapperWallMs": wrapper_wall, "wrapperCpuMs": wrapper_cpu,
                                  "sectionBytes": [len(value) for value in sections],
                                  "sectionsSha256": [sha(value) for value in sections]}

    def accept_rasters(self, header, sections):
        if header.get("compositeAbi") != "lean-composite-v1":
            return []
        if "rasterWgsl" in header:
            self.shader_version = header["shaderVersion"]
        for raster in header.get("rasters", []):
            index = raster["id"]
            self.have.add(index)
            self.raster_sizes[index] = (raster["width"], raster["height"])
            if "pixelsSection" in raster:
                self.pixels[index] = (*self.raster_sizes[index], section(raster, sections, "pixelsSection"))
        for index in header.get("release", []):
            self.have.discard(index)
            self.pixels.pop(index, None)
            self.raster_sizes.pop(index, None)
        return self.replay.decode_ops(section(header, sections, "compositeSection"), header["compositeOps"])

    def acknowledge(self, header):
        if self.shell is not None:
            token = header.get("nativeLinkFrame")
            require(isinstance(token, int) and token > 0, "missing positive native link token")
            self.token = token
            if "scrollPosition" in header:
                require(isinstance(header["scrollPosition"], int), "invalid native scroll position")
                self.scroll = header["scrollPosition"]

    def hit(self, token, point):
        return self.query({"op": "nativeLinkHit", "frame": token, "x": point[0], "y": point[1]}, size=(1, 1))


def fallback_verdict(case, stage, header, baseline):
    composed = header.get("compositeAbi") == "lean-composite-v1"
    reasons = header.get("compositeFallback", [])
    marked = any(key in stage for key in ("find", "selection", "splash")) and case["shell"]
    if marked:
        require(not composed and "marks" in reasons, "marks must explicitly fall back")
        return "required-marks-fallback"
    if not case["layerEligible"]:
        require(not composed and "no-layers" in reasons, "plain HTML control must report no-layers")
        if not case["animated"]:
            require(header.get("nativeAnimation") is not True, "static control reports animation")
        return "required-html-layout-fallback" if case["animated"] else "required-static-fallback"
    if baseline and case["shell"] and not composed:
        require(reasons and set(reasons) <= {"marks", "no-layers"}, "unexpected legacy fallback reason: " + repr(reasons))
        return "legacy-no-layers-fallback" if "no-layers" in reasons else "legacy-native-token-fallback"
    require(composed, "supported ordinary browser case did not composite: " + repr(reasons))
    if stage["name"] in {"repeat", "end-repeat"}:
        require(header.get("compositeSame") is True, "identical frame did not report compositeSame")
    return "required-composite"


def compare_native_hits(plain, composite, plain_header, comp_header):
    if plain.shell is None:
        return None
    ptoken, ctoken = plain_header["nativeLinkFrame"], comp_header["nativeLinkFrame"]
    require(isinstance(ptoken, int) and ptoken > 0 and isinstance(ctoken, int) and ctoken > 0,
            "each independent session needs its own positive token")
    prior = None
    if plain.previous_positive is not None:
        point, expected = plain.previous_positive
        old_plain, old_comp = plain.hit(plain.token, point), composite.hit(composite.token, point)
        require(old_plain == expected and old_comp == expected, "old shown token no longer names its original link")
        prior = {"point": point, "plainToken": plain.token, "compositeToken": composite.token, "target": expected}
    shell_info = plain.query({"op": "shellInfo", "shell": plain.shell, "width": plain.width}, size=(1, 1))
    comp_info = composite.query({"op": "shellInfo", "shell": composite.shell, "width": composite.width}, size=(1, 1))
    require(shell_info == comp_info, "independent shell metrics differ")
    top = shell_info["full"]
    positive, points = None, []
    for css_y in range(16, 241, 20):
        point = [16 * plain.scale, top + css_y * plain.scale]
        if point[1] >= plain.height:
            continue
        first, second = plain.hit(ptoken, point), composite.hit(ctoken, point)
        require(first == second, "native hit reply differs at " + repr(point))
        points.append({"point": point, "target": first})
        if first is not None:
            href = first.get("href", "")
            require(any(href.endswith(value) for value in plain.case["hrefs"]), "unexpected link target")
            positive = (point, first)
    if plain.case["hrefs"]:
        require(positive is not None, "link checks found no real positive link")
    else:
        require(positive is None, "standalone SVG without links returned a page link")
    plain.previous_positive = composite.previous_positive = positive
    return {"shellHeightDevicePixels": top, "positiveLinkRequired": bool(plain.case["hrefs"]), "currentPlainToken": ptoken,
            "currentCompositeToken": ctoken, "points": points, "retainedShown": prior}


def compare_frame(replay, case, stage, plain, composite, phead, psections, chead, csections, baseline):
    verdict = fallback_verdict(case, stage, chead, baseline)
    ops = composite.accept_rasters(chead, csections)
    pixel_data = section(phead, psections, "pixelsSection")
    require(len(pixel_data) == plain.width * plain.height * 4, "wrong plain pixel byte count")
    if chead.get("compositeAbi") == "lean-composite-v1":
        pixels = replay.compare_composite(chead, ops, composite.pixels, phead, psections, plain.width, plain.height)
        require(pixels.get("above64", 1) == 0 and pixels.get("fractionAbove8", 1) <= 0.01
                and not pixels.get("missingRasters"), "CPU composite picture mismatch: " + repr(pixels))
    else:
        for name in ("dataSection", "tilesSection"):
            require(section(phead, psections, name) == section(chead, csections, name), "fallback scene differs: " + name)
        pixels = {"fallbackSceneBytesExact": True, "plainPixelsSha256": sha(pixel_data)}
    layout_hashes = None
    if case["shell"]:
        require(not phead.get("diagnostics"), "visible browser fixture was rejected or diagnosed")
        for key in META_FIELDS:
            require((key in phead, phead.get(key)) == (key in chead, chead.get(key)), "browser metadata differs: " + key)
        first, second = layout_bytes(phead, psections), layout_bytes(chead, csections)
        require(first == second, "layout section bytes differ")
        layout_hashes = [sha(value) for value in first]
    else:
        for key in ("width", "height", "nativeAnimation", "compositorNextMs", "nextZoomUnit"):
            require((key in phead, phead.get(key)) == (key in chead, chead.get(key)), "phone metadata differs: " + key)
    hits = compare_native_hits(plain, composite, phead, chead)
    if case.get("svg") and stage["name"] == "end":
        top = hits["shellHeightDevicePixels"]
        x, y = 312 * plain.scale, top + 100 * plain.scale
        offset = 4 * (y * plain.width + x)
        require(pixel_data[offset:offset + 3] == bytes([159, 52, 120]), "offscreen-base fixture did not enter the visible plain picture")
    return {"verdict": verdict, "pixels": pixels, "layoutSha256": layout_hashes,
            "nativeHits": hits, "plainPixelsSha256": sha(pixel_data), "ops": ops,
            "heldRasters": sorted(composite.have)}


def check_run(args, replay, lib, identity, planned):
    global ACTIVE_RECEIPT
    rows, setups, failures, eligibility, unsupported = [], [], [], [], []
    ACTIVE_RECEIPT = {"kind": "correctness", "engine": identity, "plan": planned,
                      "rows": rows, "sessionReceipts": setups, "failures": failures,
                      "eligibility": eligibility, "unsupportedSourceDiagnostics": unsupported}
    available = {row["id"]: row for row in cases(args.repo)}
    # A third independent session diagnoses eligibility without shell or native
    # tokens. It never serves as the oracle for the compared browser streams.
    for spec in planned["cases"]:
        original = available[spec["id"]]
        if not original["shell"] or not original["animated"]:
            continue
        for scale in planned["scales"]:
            probe_case = {**original, "shell": False}
            probe = BrowserSession(replay, lib, args.lib, probe_case, scale)
            try:
                for stage in ({"name": "initial", "ms": 0}, {"name": "moving", "ms": 256}):
                    request = probe.request(stage, True, False)
                    header, sections, timing = probe.render(request)
                    probe.accept_rasters(header, sections)
                    count_request = {**request, "op": "layerCount", "layerScales": [scale], "layerHave": sorted(probe.have)}
                    count = probe.query(count_request, document=True)
                    eligibility.append({"case": original["id"], "scale": scale, "stage": stage,
                                        "request": request, "header": tiny_header(header),
                                        "fallbackReasons": header.get("compositeFallback", []),
                                        "composite": header.get("compositeAbi") == "lean-composite-v1",
                                        "layerCount": count, "call": timing})
            finally:
                setups.append({"case": original["id"], "scale": scale, "mode": "independent-no-shell-eligibility",
                               "events": probe.events, "loadedFonts": probe.loaded_fonts})
                probe.close()
    # Preserve the originally valid SVG-link source and its actual diagnostic.
    # It is an unsupported-source control, never rendered-link acceptance.
    svg = available["standalone-svg"]
    for scale in planned["scales"] if planned["unsupportedSourceDiagnosticCalls"] else []:
        rejected = {**svg, "file": HERE / "fixtures/browser-standalone-link-unsupported.svg"}
        probe = BrowserSession(replay, lib, args.lib, rejected, scale)
        try:
            request = probe.request({"name": "initial", "ms": 0}, False, False)
            header, sections, elapsed = probe.render(request)
            diagnostics = header.get("diagnostics", [])
            require(any(item.get("action") == "SVG not drawn" and "unsupported attribute on a: href" in item.get("message", "")
                        for item in diagnostics), "known SVG-link source diagnostic changed; review this control explicitly")
            unsupported.append({"scale": scale, "request": request, "diagnostics": diagnostics,
                                "header": tiny_header(header), "call": elapsed})
        finally:
            setups.append({"case": "standalone-svg-link-unsupported", "scale": scale, "mode": "diagnostic-only",
                           "events": probe.events, "loadedFonts": probe.loaded_fonts})
            probe.close()
    for spec in planned["cases"]:
        case = available[spec["id"]]
        for scale in planned["scales"]:
            first, second = None, None
            try:
                first = BrowserSession(replay, lib, args.lib, case, scale)
                second = BrowserSession(replay, lib, args.lib, case, scale)
                image_hashes = {}
                for stage in spec["correctnessStages"]:
                    row = {"case": case["id"], "scale": scale, "stage": stage}
                    try:
                        preq = first.request(stage, False, True)
                        creq = second.request(stage, True, True)
                        row["plainRequest"], row["compositeRequest"] = preq, creq
                        phead, psections, ptime = first.render(preq)
                        chead, csections, ctime = second.render(creq)
                        row.update(plainHeader=tiny_header(phead), compositeHeader=tiny_header(chead),
                                   plainCall=ptime, compositeCall=ctime)
                        row["comparison"] = compare_frame(replay, case, stage, first, second,
                                                           phead, psections, chead, csections, args.baseline_mode)
                        image_hashes[stage["name"]] = row["comparison"]["plainPixelsSha256"]
                        first.acknowledge(phead)
                        second.acknowledge(chead)
                        row["passed"] = True
                    except Exception as error:
                        row.update(passed=False, error=f"{type(error).__name__}: {error}")
                        failures.append({"case": case["id"], "scale": scale, "stage": stage["name"], "error": row["error"]})
                        rows.append(row)
                        break  # a rejected frame must not advance the displayed-token state
                    rows.append(row)
                if "moving" in image_hashes:
                    changed = image_hashes["initial"] != image_hashes["moving"]
                    require(changed == case["animated"], "fixture animation/static negative control failed")
            except Exception as error:
                failures.append({"case": case["id"], "scale": scale, "error": f"{type(error).__name__}: {error}"})
            finally:
                for mode, session in (("plain", first), ("composite", second)):
                    if session is not None:
                        setups.append({"case": case["id"], "scale": scale, "mode": mode,
                                       "events": session.events, "loadedFonts": session.loaded_fonts})
                        session.close()
            print(f"correctness {case['id']} {scale}x: {len(rows)} rows so far, {len(failures)} failures", flush=True)
    return {"kind": "correctness", "engine": identity, "plan": planned, "rows": rows,
            "sessionReceipts": setups, "eligibility": eligibility, "unsupportedSourceDiagnostics": unsupported,
            "failures": failures, "passed": not failures,
            "expectedFramePairs": planned["correctnessFramePairs"], "observedFramePairs": len(rows),
            "legacyFallbackRows": sum(row.get("comparison", {}).get("verdict", "").startswith("legacy-") for row in rows)}


def timing_stage(index, shell):
    stage = {"name": "timing", "ms": index * 16}
    if index == 0:
        phase = "initial"
    elif shell and index in (8, 16, 24):
        phase = {8: "mutation-loading-b", 16: "mutation-loading-a", 24: "mutation-scroll-b"}[index]
    elif not shell:
        phase = "steady-no-shell"
    else:
        phase = "steady-top-a" if index < 8 else "steady-loading-b" if index < 16 else "steady-top-a-return" if index < 24 else "steady-scroll-b"
    if shell and index in (8, 16):
        stage["loading"] = True if index == 8 else None
    if shell and index == 24:
        stage["wheel"] = -80
    return stage, phase


def measure_run(args, replay, lib, identity, planned):
    global ACTIVE_RECEIPT
    rows, sessions = [], []
    ACTIVE_RECEIPT = {"kind": "non-cpu-render-call-measurement", "engine": identity,
                      "plan": planned, "runIndex": args.run_index, "rows": rows,
                      "sessionReceipts": sessions}
    modes = ["plain", "composite"] if args.run_index % 2 else ["composite", "plain"]
    available = {case["id"]: case for case in cases(args.repo)}
    for spec in planned["cases"]:
        case = available[spec["id"]]
        for scale in planned["scales"]:
            for mode in modes:
                session = BrowserSession(replay, lib, args.lib, case, scale)
                try:
                    for index in range(33):
                        stage, phase = timing_stage(index, case["shell"])
                        request = session.request(stage, mode == "composite", False)
                        require(request["cpu"] is False and "compositeCpu" not in request, "CPU option leaked into timing")
                        header, sections, elapsed = session.render(request)
                        if mode == "composite":
                            verdict = fallback_verdict(case, stage, header, args.baseline_mode)
                            session.accept_rasters(header, sections)
                        else:
                            require(header.get("compositeAbi") is None, "plain mode returned composite")
                            verdict = "plain"
                        session.acknowledge(header)
                        rows.append({"case": case["id"], "scale": scale, "mode": mode,
                                     "index": index, "phase": phase, "animationMs": stage["ms"],
                                     "request": request, "header": tiny_header(header), "verdict": verdict,
                                     "newRasters": len(header.get("rasters", [])),
                                     "releasedRasters": len(header.get("release", [])),
                                     "heldRasters": len(session.have), "heldRasterBytes": sum(w * h * 4 for w, h in session.raster_sizes.values()),
                                     **elapsed})
                finally:
                    sessions.append({"case": case["id"], "scale": scale, "mode": mode,
                                     "events": session.events, "loadedFonts": session.loaded_fonts})
                    session.close()
                print(f"timing run {args.run_index}: {case['id']} {scale}x {mode}: 33 calls", flush=True)
    require(len(rows) == planned["timing"]["selectedRenderCalls"], "wrong raw timing denominator")
    summary = []
    keys = sorted({(row["case"], row["scale"], row["mode"], row["phase"]) for row in rows})
    for case, scale, mode, phase in keys:
        values = [row["renderMs"] for row in rows if (row["case"], row["scale"], row["mode"], row["phase"]) == (case, scale, mode, phase)]
        summary.append({"case": case, "scale": scale, "mode": mode, "phase": phase, "count": len(values),
                        "minMs": min(values), "medianMs": statistics.median(values), "maxMs": max(values)})
    return {"kind": "non-cpu-render-call-measurement", "engine": identity, "plan": planned,
            "runIndex": args.run_index, "modeOrder": modes, "rows": rows,
            "summary": summary, "sessionReceipts": sessions, "passed": True}


def series(args):
    started = time.monotonic()
    output = args.output
    output.mkdir(parents=True, exist_ok=False)
    planned = plan(args.repo)
    write_json(output / "plan-before-execution.json", planned)
    records = []
    for run in range(1, 6):
        order = ["before", "after"] if run % 2 else ["after", "before"]
        for label in order:
            library = args.before_lib if label == "before" else args.after_lib
            require(library is not None, "missing measurement engine")
            target = output / f"run-{run}-{label}.json"
            invocation = [sys.executable, str(Path(__file__).resolve()), "measure", "--repo", str(args.repo),
                          "--lib", str(library), "--output", str(target), "--run-index", str(run)]
            if label == "before":
                invocation.append("--baseline-mode")
            remaining = 1200 - (time.monotonic() - started)
            require(remaining > 0, "whole measurement series exceeded 1200 seconds")
            with target.with_suffix(".log").open("w") as log:
                process = subprocess.run(invocation, stdout=log, stderr=subprocess.STDOUT, timeout=remaining, check=False,
                                         env={**os.environ, "FOAFNAUT_AUDIO_SINK": "null", "FOAFNAUT_LEAN_THREADS": "2", "LEAN_STACK_SIZE_KB": "16384", "LEAN_NUM_THREADS": "2"})
            record = {"run": run, "label": label, "command": invocation, "exitCode": process.returncode,
                      "receipt": str(target), "receiptSha256": file_sha(target) if target.exists() else None,
                      "logSha256": file_sha(target.with_suffix(".log"))}
            records.append(record)
            child = json.loads(target.read_text()) if target.exists() else {}
            unchanged = child.get("plan", {}).get("sourceHashes") == planned["sourceHashes"]
            same_fixtures = [(item["id"], item["sha256"]) for item in child.get("plan", {}).get("cases", [])] == [(item["id"], item["sha256"]) for item in planned["cases"]]
            record.update(sourceHashesUnchanged=unchanged, fixturesUnchanged=same_fixtures,
                          observedRenderCalls=len(child.get("rows", [])))
            write_json(output / "series.json", {"plan": planned, "runs": records,
                       "passed": len(records) == 10 and all(row["exitCode"] == 0 and row["sourceHashesUnchanged"] and row["fixturesUnchanged"] and row["observedRenderCalls"] == 660 for row in records),
                       "elapsedSeconds": time.monotonic() - started})
            require(process.returncode == 0, "measurement child failed; preserved receipt and log: " + str(target))
            require(unchanged and same_fixtures, "harness/helper/contract/fixtures changed during before/after pairs")
            print(f"pair {run} {label}: 660 calls complete", flush=True)
    return 0


def isolated_series(args, planned):
    """Bound native/NumPy address-space retention to one workload and scale.

    A child failure stays a failure in the complete denominator. Other isolated
    workloads still run, and every receipt/log remains available for diagnosis.
    """
    require(not args.output.exists(), "refusing to overwrite a prior receipt")
    parts = args.output.with_suffix(".parts")
    parts.mkdir(parents=True, exist_ok=False)
    write_json(args.output.with_suffix(".plan.json"), planned)
    started = time.monotonic()
    correctness = args.mode == "check"
    expected = planned["correctnessFramePairs"] if correctness else planned["timing"]["selectedRenderCalls"]
    result = {"kind": "isolated-browser-correctness" if correctness else "isolated-non-cpu-render-call-measurement",
              "plan": planned, "started": utc(), "runIndex": args.run_index,
              "hostBefore": host_state(), "command": sys.argv, "runs": [], "rows": [],
              "eligibility": [], "unsupportedSourceDiagnostics": [], "sessionReceipts": [],
              "summary": [], "failures": [], "passed": False, "inProgress": True,
              "expectedFramePairs" if correctness else "expectedRenderCalls": expected}
    write_json(args.output, result)
    for case in planned["cases"]:
        for scale in planned["scales"]:
            target = parts / f"{case['id']}-{scale}x.json"
            invocation = [sys.executable, str(Path(__file__).resolve()), args.mode, "--repo", str(args.repo),
                          "--lib", str(args.lib), "--output", str(target), "--case", case["id"], "--scale", str(scale),
                          "--run-index", str(args.run_index)]
            if args.baseline_mode:
                invocation.append("--baseline-mode")
            if args.quick:
                invocation.append("--quick")
            error = None
            exit_code = None
            try:
                remaining = 1200 - (time.monotonic() - started)
                require(remaining > 0, "complete isolated run exceeded 1200 seconds")
                with target.with_suffix(".log").open("w") as log:
                    run = subprocess.run(invocation, stdout=log, stderr=subprocess.STDOUT,
                                         timeout=min(600, remaining), check=False,
                                         env={**os.environ, "FOAFNAUT_AUDIO_SINK": "null", "FOAFNAUT_LEAN_THREADS": "2", "LEAN_STACK_SIZE_KB": "16384", "LEAN_NUM_THREADS": "2"})
                exit_code = run.returncode
            except Exception as exception:
                error = f"{type(exception).__name__}: {exception}"
            child = json.loads(target.read_text()) if target.exists() else {}
            record = {"case": case["id"], "scale": scale, "command": invocation,
                      "receipt": str(target), "exitCode": exit_code, "error": error,
                      "receiptSha256": file_sha(target) if target.exists() else None,
                      "logSha256": file_sha(target.with_suffix(".log")) if target.with_suffix(".log").exists() else None}
            result["runs"].append(record)
            for key in ("rows", "eligibility", "unsupportedSourceDiagnostics", "sessionReceipts", "failures", "summary"):
                result[key].extend(child.get(key, []))
            if exit_code != 0 or not child.get("passed") or error:
                result["failures"].append({"case": case["id"], "scale": scale, "error": error or child.get("error") or "isolated worker failed"})
            if child.get("plan", {}).get("sourceHashes") != planned["sourceHashes"]:
                result["failures"].append({"case": case["id"], "scale": scale, "error": "harness/helper/contract changed during isolated run"})
            child_fixtures = child.get("plan", {}).get("cases", [])
            if len(child_fixtures) != 1 or child_fixtures[0].get("sha256") != case["sha256"]:
                result["failures"].append({"case": case["id"], "scale": scale, "error": "fixture changed during isolated run"})
            if child.get("engine"):
                if "engine" not in result:
                    result["engine"] = child["engine"]
                elif child["engine"] != result["engine"]:
                    result["failures"].append({"case": case["id"], "scale": scale, "error": "engine/font identity changed during isolated run"})
            result["elapsedSeconds"] = time.monotonic() - started
            result["observedFramePairs" if correctness else "observedRenderCalls"] = len(result["rows"])
            write_json(args.output, result)
            print(f"isolated {args.mode} {case['id']} {scale}x: exit {exit_code}, {len(child.get('rows', []))} rows", flush=True)
    for key, count in (("rows", expected),
                       ("eligibility", planned["additionalEligibilityRenderCalls"] if correctness else 0),
                       ("unsupportedSourceDiagnostics", planned["unsupportedSourceDiagnosticCalls"] if correctness else 0)):
        if len(result[key]) != count:
            result["failures"].append({"error": f"wrong {key} denominator: {len(result[key])}, expected {count}"})
    result.update(passed=not result["failures"], inProgress=False, completed=utc(), hostAfter=host_state(),
                  legacyFallbackRows=sum(row.get("comparison", {}).get("verdict", "").startswith("legacy-") for row in result["rows"]))
    write_json(args.output, result)
    return 0 if result["passed"] else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["plan", "check", "measure", "pair"])
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--lib", type=Path)
    parser.add_argument("--before-lib", type=Path)
    parser.add_argument("--after-lib", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--baseline-mode", action="store_true")
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--run-index", type=int, default=1)
    parser.add_argument("--case", choices=["html-transform", "mixed-html-svg", "standalone-svg", "phone-no-shell", "static-html"])
    parser.add_argument("--scale", type=int, choices=SCALES)
    args = parser.parse_args()
    # web_render_shim.c reads this variable; the Lean CLI variables below do
    # not size the task pool or worker stacks of a loaded native library.
    os.environ["FOAFNAUT_LEAN_THREADS"] = "2"
    os.environ["FOAFNAUT_AUDIO_SINK"] = "null"
    args.repo = args.repo.resolve(strict=True)
    planned = plan(args.repo, args.quick, args.case, args.scale)
    if args.mode == "plan":
        write_json(args.output, planned)
        print(json.dumps({"plan": str(args.output), "correctnessFramePairs": planned["correctnessFramePairs"], "timing": planned["timing"]}))
        return 0
    require(not args.quick or args.mode == "check", "--quick is a correctness preflight only")
    require((args.case is None and args.scale is None) or args.mode in {"check", "measure"}, "case/scale selection is a worker control")
    require(shutil.disk_usage(args.output.parent if args.output.parent.exists() else HERE).free >= 4 * 1024**3,
            "less than 4 GiB free disk")
    if args.mode == "pair":
        return series(args)
    require(args.lib is not None, "--lib is required")
    args.lib = args.lib.resolve(strict=True)
    if args.mode in {"check", "measure"} and (args.case is None or args.scale is None):
        return isolated_series(args, planned)
    require(not args.output.exists(), "refusing to overwrite a prior receipt")
    identity = engine_identity(args.lib, args.baseline_mode)
    before = host_state()
    write_json(args.output.with_suffix(".plan.json"), planned)
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    os.environ.setdefault("LEAN_STACK_SIZE_KB", "16384")
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    os.environ["FOAFNAUT_AUDIO_SINK"] = "null"
    replay = replay_module(args.repo)
    lib = replay.load(str(args.lib))
    lib.web_session_font_call_bin.restype = ctypes.c_void_p
    lib.web_session_font_call_bin.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_uint32,
                                             ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint32]
    started = time.monotonic()
    try:
        result = check_run(args, replay, lib, identity, planned) if args.mode == "check" else measure_run(args, replay, lib, identity, planned)
    except Exception as error:
        result = {**ACTIVE_RECEIPT, "passed": False, "error": f"{type(error).__name__}: {error}",
                  "traceback": traceback.format_exc(), "engine": identity, "plan": planned}
    result.update(started=before["at"], completed=utc(), elapsedSeconds=time.monotonic() - started,
                  hostBefore=before, hostAfter=host_state(), command=sys.argv,
                  maxRss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                  maxRssUnit="bytes" if sys.platform == "darwin" else "KiB",
                  processMemory=[line for line in Path("/proc/self/status").read_text().splitlines()
                                 if line.startswith(("VmPeak:", "VmSize:", "VmHWM:", "VmRSS:", "Threads:"))] if Path("/proc/self/status").exists() else [],
                  timingBoundary="render_raw: request JSON encode + ctypes/native call; excludes packet copy/free/decode, CPU reference and GPU")
    write_json(args.output, result)
    print(json.dumps({"receipt": str(args.output), "passed": result["passed"],
                      "observedRows": len(result.get("rows", [])), "error": result.get("error")}))
    return 0 if result["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
