// boxes.js: the element boxes of a page, the same code in every renderer (Chromium, Mobile
// Safari, Foafnaut's BubblePopJS), so that the boxes are measured the same way everywhere.
// Evaluated as an expression; its value is a JSON string:
//   {scrollWidth, scrollHeight, innerWidth, innerHeight, elements:[{path, tag, id, cls,
//    x, y, w, h, display, visibility, position, closedDetails}]}
// x, y, w, h: getBoundingClientRect in CSS px, plus the scroll offset (document coordinates).
// path: the element names from the root with the index among element siblings of the same
// name, e.g. "html/body[0]/div[2]/p[0]". Elements of head and of the excluded names are left out.
// layoutDiffWalk(chunk, done): with a chunk size, the walk measures that many elements in each
// task (setTimeout) and calls done(json) at the end (ours-capture.ts: one BubblePopJS turn has
// a step budget); with no chunk it returns the JSON at once (the last line).
(function () {
  function layoutDiffWalk(chunk, done) {
    var SKIP = {HEAD: 1, SCRIPT: 1, STYLE: 1, META: 1, LINK: 1, TITLE: 1, NOSCRIPT: 1, TEMPLATE: 1, BASE: 1};
    var out = [], sx = window.scrollX || 0, sy = window.scrollY || 0;
    var root = document.documentElement, stack = root ? [[root, root.tagName.toLowerCase()]] : [];
    function r1(v) { return Math.round(v * 10) / 10; }
    // Inside a closed <details> and not in its summary: the content is not rendered (HTML
    // §4.11.1), but Chromium lays it out when a script asks for its geometry
    // (content-visibility: hidden), so its boxes are not 0x0 there. Recorded so that the
    // comparison leaves such elements out in every renderer.
    function inClosedDetails(el) {
      for (var c = el, p = el.parentElement; p; c = p, p = p.parentElement) {
        if (p.tagName && p.tagName.toUpperCase() === "DETAILS" && !p.hasAttribute("open")) {
          var s = p.firstElementChild;
          while (s && s.tagName.toUpperCase() !== "SUMMARY") s = s.nextElementSibling;
          if (c !== s) return true;
        }
      }
      return false;
    }
    function one(el, path) {
      var r = el.getBoundingClientRect(), cs = getComputedStyle(el);
      var cls = typeof el.className === "string" ? el.className : (el.getAttribute("class") || "");
      out.push({path: path, tag: el.tagName.toLowerCase(), id: el.id || "", cls: String(cls).slice(0, 80),
        x: r1(r.left + sx), y: r1(r.top + sy), w: r1(r.width), h: r1(r.height),
        display: cs.display, visibility: cs.visibility, position: cs.position, closedDetails: inClosedDetails(el)});
      var counts = {}, kids = [], c = el.firstElementChild;
      while (c) {
        var t = c.tagName.toUpperCase();
        var n = counts[t] || 0; counts[t] = n + 1;
        if (!SKIP[t]) kids.push([c, path + "/" + t.toLowerCase() + "[" + n + "]"]);
        c = c.nextElementSibling;
      }
      for (var i = kids.length - 1; i >= 0; i--) stack.push(kids[i]);
    }
    function result() {
      var se = document.scrollingElement || root;
      // texts: the text of each element with an id and the attribute data-capture-text, so that
      // the answers that a page script writes can be compared between renderers (the portfolio
      // pages, tools/portfolio-check.py).
      var texts = {}, marked = document.querySelectorAll("[data-capture-text]");
      for (var i = 0; i < marked.length; i++) if (marked[i].id) texts[marked[i].id] = marked[i].textContent;
      return JSON.stringify({scrollWidth: se ? se.scrollWidth : 0, scrollHeight: se ? se.scrollHeight : 0,
        innerWidth: window.innerWidth, innerHeight: window.innerHeight, elements: out, texts: texts});
    }
    if (!chunk) { while (stack.length) { var it = stack.pop(); one(it[0], it[1]); } return result(); }
    function step() {
      for (var k = 0; k < chunk && stack.length; k++) { var it = stack.pop(); one(it[0], it[1]); }
      if (stack.length) setTimeout(step, 0); else done(result());
    }
    step();
  }
  if (typeof window !== "undefined" && window.__layoutDiffChunk) {
    layoutDiffWalk(window.__layoutDiffChunk, window.__layoutDiffDone);
    return "";
  }
  return layoutDiffWalk(0);
})()
