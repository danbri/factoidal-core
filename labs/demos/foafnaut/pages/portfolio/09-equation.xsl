<?xml version="1.0" encoding="UTF-8"?>
<!-- Portfolio page: an XSLT 4.0 stylesheet run by the browser. It reads 09-equation.xml (an
     equation in Content MathML and the values of its constants) and calls the browser's computer
     algebra, TOAN (namespace urn:factoidal:toan; issue
     https://github.com/danbri/factoidal-core/issues/1593):
       toan:subst    put a value in place of a symbol
       toan:diff     differentiate
       toan:sum      a finite sum over integer points
       toan:sample   exact values at equally spaced points
       toan:value    the exact value, p or p/q
       toan:present  Presentation MathML, for the display
     For each combination of the constants it writes one curve of the plot and one set of formulas;
     the page script only shows the combination that the range inputs choose. -->
<xsl:stylesheet version="4.0" xmlns:xsl="http://www.w3.org/1999/XSL/Transform"
 xmlns:xs="http://www.w3.org/2001/XMLSchema" xmlns:toan="urn:factoidal:toan"
 xmlns:m="http://www.w3.org/1998/Math/MathML" xmlns:f="urn:foafnaut:portfolio"
 xmlns:array="http://www.w3.org/2005/xpath-functions/array"
 exclude-result-prefixes="#all" expand-text="yes">
 <xsl:output method="html"/>

 <xsl:variable name="eq" select="/equation-demo/equation"/>
 <xsl:variable name="var" select="string($eq/@var)"/>
 <!-- The equation as a string of Content MathML, the form the TOAN functions read. -->
 <xsl:variable name="expr" select="serialize($eq/m:math)"/>
 <xsl:variable name="consts" select="/equation-demo/constant"/>
 <xsl:variable name="x0" select="number($eq/@from)"/>
 <xsl:variable name="x1" select="number($eq/@to)"/>
 <xsl:variable name="y0" select="number($eq/@y-from)"/>
 <xsl:variable name="y1" select="number($eq/@y-to)"/>
 <xsl:variable name="n" select="xs:integer($eq/@samples)"/>
 <xsl:variable name="sum" select="/equation-demo/sum"/>
 <!-- The plot area, in SVG user units. -->
 <xsl:variable name="W" select="600"/>
 <xsl:variable name="H" select="360"/>
 <xsl:variable name="L" select="44"/>
 <xsl:variable name="T" select="14"/>
 <xsl:variable name="PW" select="540"/>
 <xsl:variable name="PH" select="316"/>

 <xsl:function name="f:px" as="xs:double">
  <xsl:param name="x" as="xs:double"/>
  <xsl:sequence select="round(($L + ($x - $x0) * $PW div ($x1 - $x0)) * 10) div 10"/>
 </xsl:function>
 <xsl:function name="f:py" as="xs:double">
  <xsl:param name="y" as="xs:double"/>
  <!-- Values far outside the plot are drawn just outside it; the svg element clips them. -->
  <xsl:variable name="c" select="if ($y ne $y) then $y0 - 1 else max(($y0 - 1, min(($y1 + 1, $y))))"/>
  <xsl:sequence select="round(($T + ($y1 - $c) * $PH div ($y1 - $y0)) * 10) div 10"/>
 </xsl:function>
 <!-- The x of sample i. -->
 <xsl:function name="f:xi" as="xs:double">
  <xsl:param name="i" as="xs:integer"/>
  <xsl:sequence select="$x0 + $i * ($x1 - $x0) div $n"/>
 </xsl:function>
 <!-- The points of a curve, from the values that toan:sample gives. -->
 <xsl:function name="f:points" as="xs:string*">
  <xsl:param name="ys" as="xs:double*"/>
  <xsl:sequence select="for $i in 1 to count($ys) return f:px(f:xi($i - 1)) || ',' || f:py($ys[$i])"/>
 </xsl:function>
 <!-- An expression with each constant replaced by its value: the values are those of positions
      $pos (1-based) in the constants' value lists. -->
 <xsl:function name="f:bind" as="xs:string">
  <xsl:param name="e" as="xs:string"/>
  <xsl:param name="pos" as="xs:integer*"/>
  <xsl:sequence select="fold-left(1 to count($consts), $e, fn($acc, $j) {
    toan:subst($acc, string($consts[$j]/@name), tokenize($consts[$j]/@values, ' ')[$pos[$j]]) })"/>
 </xsl:function>
 <!-- Presentation MathML of a TOAN result, as nodes. -->
 <xsl:function name="f:show" as="node()*">
  <xsl:param name="e" as="xs:string"/>
  <xsl:sequence select="parse-xml(toan:present($e))/*"/>
 </xsl:function>

 <!-- Every combination of the constants: the positions (1-based) of their values, as a string
      "i j k" for each combination. -->
 <xsl:variable name="combos" as="xs:string*" select="
   fold-left($consts, '', fn($acc, $c) {
     for $a in $acc, $p in 1 to count(tokenize($c/@values, ' ')) return normalize-space($a || ' ' || $p) })"/>
 <xsl:variable name="default" as="xs:integer*" select="
   for $c in $consts return index-of(tokenize($c/@values, ' '), string($c/@default))[1]"/>
 <!-- The sum's body: f with the index in place of the variable. -->
 <xsl:variable name="body" select="toan:subst($expr, $var,
   '&lt;math xmlns=&quot;http://www.w3.org/1998/Math/MathML&quot;&gt;&lt;ci&gt;' || $sum/@index || '&lt;/ci&gt;&lt;/math&gt;')"/>

 <!-- The sum with the constants as symbols, computed once. -->
 <xsl:variable name="sumExpr" select="toan:sum($body, $sum/@index, xs:integer($sum/@from), xs:integer($sum/@to))"/>
 <!-- Everything that the page shows for one combination, computed once: the key of the
      combination, f and f' with the constants bound, the points of both curves, the sum. -->
 <xsl:variable name="data" as="map(*)*" select="
   for $c in $combos
   let $pos := tokenize($c, ' ') ! xs:integer(.)
   let $fx := f:bind($expr, $pos)
   let $dx := toan:diff($fx, $var)
   return map {
     'key': string-join($pos ! (. - 1), '-'),
     'default': deep-equal($pos, $default),
     'f': $fx, 'd': $dx,
     'fp': f:points(toan:sample($fx, $var, $x0, $x1, $n)),
     'dp': f:points(toan:sample($dx, $var, $x0, $x1, $n)),
     'sum': toan:value(f:bind($sumExpr, $pos)) }"/>

 <xsl:template match="/equation-demo">
  <html lang="en">
   <head>
    <meta charset="utf-8"/>
    <meta name="viewport" content="width=device-width"/>
    <title>{@title}</title>
    <link rel="stylesheet" href="portfolio.css"/>
    <style>
     .plot {{ width: 100%; max-width: 600px; background: #ffffff; border: 1px solid #e6e2da; }}
     .controls label {{ display: block; margin: 10px 0 2px; }}
     .controls input {{ width: 60%; max-width: 360px; vertical-align: middle; }}
     .controls button {{ font-size: 18px; min-width: 40px; min-height: 36px; }}
     .formula {{ font-size: 22px; margin: 6px 0; }}
     .key {{ font-size: 14px; color: #5a6270; }}
     .key b.f {{ color: #1a4fa0; }}
     .key b.d {{ color: #b0461e; }}
     /* Until this engine lays out MathML (issue 1593 names the session), superscripts and fractions
        are drawn with these rules. Only this browser makes this page: other browsers do not run
        XSLT 4.0. Remove them when MathML layout lands. */
     .formula mi {{ font-style: italic; }}
     .formula msup > :last-child {{ vertical-align: super; font-size: 70%; }}
     .formula mfrac {{ display: inline-block; vertical-align: middle; text-align: center; margin: 0 2px; }}
     .formula mfrac > * {{ display: block; font-size: 80%; line-height: 1.15; }}
     .formula mfrac > :first-child {{ border-bottom: 1px solid currentColor; }}
    </style>
   </head>
   <body>
    <nav class="trail"><a href="index.html">Portfolio</a><xsl:text> </xsl:text><a href="evidence.html">How the pages were checked</a></nav>
    <p class="part">Part 3. Built into the browser</p>
    <h1>{@title}</h1>
    <p class="claim">This page is an XML file with an equation and the values of its constants. The
     browser runs an XSLT 4.0 stylesheet that calls its built-in computer algebra to substitute the
     constants, differentiate, sum and evaluate with exact fractions, and to draw the plot and write
     the formulas below. Move a slider, or use its − and + buttons, to choose other constants.</p>

    <div class="formula">
     <xsl:sequence select="f:show($expr)"/>
    </div>

    <div class="controls">
     <xsl:for-each select="$consts">
      <xsl:variable name="i" select="position()"/>
      <xsl:variable name="vals" select="tokenize(@values, ' ')"/>
      <label for="in-{@name}"><i>{@name}</i> = <output id="out-{@name}">{@default}</output></label>
      <button type="button" id="dn-{@name}" aria-label="smaller {@name}">−</button><xsl:text> </xsl:text>
      <input type="range" id="in-{@name}" min="0" max="{count($vals) - 1}" step="1"
       value="{$default[$i] - 1}" data-values="{@values}"/><xsl:text> </xsl:text>
      <button type="button" id="up-{@name}" aria-label="larger {@name}">+</button>
     </xsl:for-each>
    </div>

    <svg class="plot" viewBox="0 0 {$W} {$H}" xmlns="http://www.w3.org/2000/svg" role="img" aria-label="Plot of f and its derivative">
     <rect x="{$L}" y="{$T}" width="{$PW}" height="{$PH}" fill="#fbfaf7" stroke="#d8d3c8"/>
     <!-- Grid lines and labels at the integers. -->
     <xsl:for-each select="xs:integer(ceiling($x0)) to xs:integer(floor($x1))">
      <line x1="{f:px(.)}" y1="{$T}" x2="{f:px(.)}" y2="{$T + $PH}" stroke="{if (. = 0) then '#8a8478' else '#ece8df'}"/>
      <text x="{f:px(.)}" y="{$T + $PH + 18}" font-size="12" text-anchor="middle" fill="#5a6270">{.}</text>
     </xsl:for-each>
     <xsl:for-each select="(xs:integer(ceiling($y0)) to xs:integer(floor($y1)))[. mod 2 = 0]">
      <line x1="{$L}" y1="{f:py(.)}" x2="{$L + $PW}" y2="{f:py(.)}" stroke="{if (. = 0) then '#8a8478' else '#ece8df'}"/>
      <text x="{$L - 6}" y="{f:py(.) + 4}" font-size="12" text-anchor="end" fill="#5a6270">{.}</text>
     </xsl:for-each>
     <!-- One group for each combination of the constants; the script shows one. -->
     <xsl:for-each select="$data">
      <g id="plot-{?key}" display="{if (?default) then 'inline' else 'none'}">
       <polyline points="{?dp}" fill="none" stroke="#b0461e" stroke-width="2" stroke-dasharray="6 4"/>
       <polyline points="{?fp}" fill="none" stroke="#1a4fa0" stroke-width="3"/>
       <!-- A point that moves along f, and one that moves along f', at the same x. -->
       <g>
        <circle cx="0" cy="0" r="6" fill="#1a4fa0"/>
        <animateTransform attributeName="transform" type="translate" values="{string-join(?fp, ';')}" dur="6s" repeatCount="indefinite"/>
       </g>
       <g>
        <circle cx="0" cy="0" r="5" fill="#b0461e"/>
        <animateTransform attributeName="transform" type="translate" values="{string-join(?dp, ';')}" dur="6s" repeatCount="indefinite"/>
       </g>
      </g>
     </xsl:for-each>
    </svg>
    <p class="key"><b class="f">Solid line</b>: f(<i>{$var}</i>). <b class="d">Dashed line</b>: its derivative, f′(<i>{$var}</i>).</p>

    <xsl:for-each select="$data">
     <div id="math-{?key}">
      <xsl:if test="not(?default)"><xsl:attribute name="hidden">hidden</xsl:attribute></xsl:if>
      <p>With these constants:</p>
      <div class="formula">f(<i>{$var}</i>) = <xsl:sequence select="f:show(?f)"/></div>
      <div class="formula">f′(<i>{$var}</i>) = <xsl:sequence select="f:show(?d)"/></div>
      <p>The sum of f({$sum/@index}) for {$sum/@index} = {$sum/@from} to {$sum/@to}, exact: <b>{?sum}</b></p>
     </div>
    </xsl:for-each>

    <h2>The algebra with the constants as symbols</h2>
    <div class="formula">f′(<i>{$var}</i>) = <xsl:sequence select="f:show(toan:diff($expr, $var))"/></div>
    <div class="formula">f({$sum/@from}) + … + f({$sum/@to}) = <xsl:sequence
      select="f:show($sumExpr)"/></div>

    <h2>How the page is made</h2>
    <ul>
     <li>The XML file holds the equation as Content MathML and the values of the constants.</li>
     <li>The XSLT 4.0 stylesheet calls <code>toan:subst</code>, <code>toan:diff</code>, <code>toan:sum</code>,
      <code>toan:sample</code> and <code>toan:value</code>: the browser's computer algebra, with exact fractions.</li>
     <li><code>toan:present</code> gives each formula as Presentation MathML, which the browser draws.</li>
     <li>The plot is SVG. Each point is animated with <code>animateTransform</code>.</li>
     <li>The script of the page only chooses which of the prepared curves and formulas is shown.</li>
    </ul>
    <p>Source: <a href="09-equation.xsl">09-equation.xsl</a>, <a href="09-equation.xml">09-equation.xml</a>.</p>
    <div class="limit"><b>Known limits.</b> The computer algebra does not solve equations, integrate or
     factor, and it gives no numeric value for sin, exp or ln, so the page uses a polynomial
     (<a href="https://github.com/danbri/factoidal-core/issues/1594">issue 1594</a>). A formula
     is not yet edited by hand on the page (<a href="https://github.com/danbri/factoidal-core/issues/1595">issue 1595</a>).
     This browser draws a range input as an empty box that takes no drag or arrow key yet, so each one has
     − and + buttons (<a href="https://github.com/danbri/factoidal-core/issues/1603">issue 1603</a>).</div>
    <p class="caption">Other browsers do not run XSLT 4.0 and have no such functions; they show the XML file.</p>

    <script xsl:expand-text="no">
     var names = [<xsl:value-of select="string-join($consts ! ('&quot;' || @name || '&quot;'), ', ')"/>];
     var shown = "<xsl:value-of select="string-join($default ! (. - 1), '-')"/>";
     function choose() {
       var parts = names.map(function (n) { return document.getElementById("in-" + n).value; });
       var key = parts.join("-");
       names.forEach(function (n, i) {
         var input = document.getElementById("in-" + n);
         document.getElementById("out-" + n).textContent = input.getAttribute("data-values").split(" ")[Number(parts[i])];
       });
       if (key === shown) return;
       document.getElementById("plot-" + shown).setAttribute("display", "none");
       document.getElementById("math-" + shown).hidden = true;
       document.getElementById("plot-" + key).setAttribute("display", "inline");
       document.getElementById("math-" + key).hidden = false;
       shown = key;
     }
     names.forEach(function (n) {
       var input = document.getElementById("in-" + n);
       input.addEventListener("input", choose);
       input.addEventListener("change", choose);
       function step(by) {
         input.value = String(Math.min(Number(input.max), Math.max(0, Number(input.value) + by)));
         choose();
       }
       document.getElementById("dn-" + n).addEventListener("click", function () { step(-1); });
       document.getElementById("up-" + n).addEventListener("click", function () { step(1); });
     });
    </script>

    <nav class="next"><a href="index.html">Portfolio</a><xsl:text> </xsl:text><a href="06-xslt4.xml">Previous: XSLT 4.0 in the browser</a><xsl:text> </xsl:text><a href="08-sparql.html">Next: A SPARQL query page</a><xsl:text> </xsl:text><a href="evidence.html">How the pages were checked</a></nav>
   </body>
  </html>
 </xsl:template>
</xsl:stylesheet>
