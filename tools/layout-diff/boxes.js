// boxes.js: the element boxes of a page, the same script in every renderer (Chromium, Mobile
// Safari, Foafnaut's BubblePopJS), so that the boxes are measured the same way everywhere.
// Evaluated as an expression; its value is a JSON string:
//   {scrollWidth, scrollHeight, innerWidth, innerHeight, elements:[{path, tag, id, cls,
//    x, y, w, h, display, visibility, position}]}
// x, y, w, h: getBoundingClientRect in CSS px, plus the scroll offset (document coordinates).
// path: the element names from the root with the index among element siblings of the same
// name, e.g. "html/body[0]/div[2]/p[0]". Elements of head and of the excluded names are left out.
(function () {
  var SKIP = {HEAD: 1, SCRIPT: 1, STYLE: 1, META: 1, LINK: 1, TITLE: 1, NOSCRIPT: 1, TEMPLATE: 1, BASE: 1};
  var out = [], sx = window.scrollX || 0, sy = window.scrollY || 0;
  function r1(v) { return Math.round(v * 10) / 10; }
  function walk(el, path) {
    var r = el.getBoundingClientRect(), cs = getComputedStyle(el);
    var cls = typeof el.className === "string" ? el.className : (el.getAttribute("class") || "");
    out.push({path: path, tag: el.tagName.toLowerCase(), id: el.id || "", cls: String(cls).slice(0, 80),
      x: r1(r.left + sx), y: r1(r.top + sy), w: r1(r.width), h: r1(r.height),
      display: cs.display, visibility: cs.visibility, position: cs.position});
    var counts = {}, c = el.firstElementChild;
    while (c) {
      var t = c.tagName.toUpperCase();
      var n = counts[t] || 0; counts[t] = n + 1;
      if (!SKIP[t]) walk(c, path + "/" + t.toLowerCase() + "[" + n + "]");
      c = c.nextElementSibling;
    }
  }
  var root = document.documentElement;
  if (root) walk(root, root.tagName.toLowerCase());
  var se = document.scrollingElement || root;
  return JSON.stringify({scrollWidth: se ? se.scrollWidth : 0, scrollHeight: se ? se.scrollHeight : 0,
    innerWidth: window.innerWidth, innerHeight: window.innerHeight, elements: out});
})()
