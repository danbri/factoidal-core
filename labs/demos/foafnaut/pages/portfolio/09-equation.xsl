<?xml version="1.0" encoding="UTF-8"?>
<!-- Portfolio page: an XSLT 4.0 stylesheet run by the browser. It reads 09-equation.xml (formulas
     in Content MathML with their units, and values of the constants) and calls the browser's
     computer algebra, TOAN (namespace urn:factoidal:toan; issue
     https://github.com/danbri/factoidal-core/issues/1593):
       toan:diff     differentiate             toan:subst    put an expression in place of a symbol
       toan:expand   multiply out and simplify toan:sum      a finite sum over integer points
       toan:units    the units, or a refusal   toan:solve    equations of degree 1 and 2
       toan:sample   exact values at points    toan:approx   a value for drawing
       toan:present  Presentation MathML, for the display
     The formulas on the page have symbols only. For each combination of the constants it writes
     one drawing; the page script only shows the combination that the range inputs choose. -->
<xsl:stylesheet version="4.0" xmlns:xsl="http://www.w3.org/1999/XSL/Transform"
 xmlns:xs="http://www.w3.org/2001/XMLSchema" xmlns:toan="urn:factoidal:toan"
 xmlns:m="http://www.w3.org/1998/Math/MathML" xmlns:f="urn:foafnaut:portfolio"
 xmlns:map="http://www.w3.org/2005/xpath-functions/map"
 xmlns:err="http://www.w3.org/2005/xqt-errors"
 exclude-result-prefixes="#all" expand-text="yes">
 <xsl:output method="html"/>

 <xsl:variable name="MML" select="'http://www.w3.org/1998/Math/MathML'"/>
 <xsl:variable name="root" select="/ball-demo"/>
 <xsl:variable name="units" select="string($root/units)"/>
 <xsl:variable name="consts" select="$root/constant"/>
 <xsl:variable name="plot" select="$root/plot"/>
 <xsl:variable name="n" select="xs:integer($plot/@samples)"/>

 <!-- A Content MathML string with one symbol. -->
 <xsl:function name="f:ci" as="xs:string">
  <xsl:param name="name" as="xs:string"/>
  <xsl:sequence select="'&lt;math xmlns=&quot;' || $MML || '&quot;&gt;&lt;ci&gt;' || $name || '&lt;/ci&gt;&lt;/math&gt;'"/>
 </xsl:function>
 <!-- The content of a Content MathML string, without its math element. -->
 <xsl:function name="f:inner" as="xs:string">
  <xsl:param name="e" as="xs:string"/>
  <xsl:sequence select="replace(substring-after($e, '&gt;'), '&lt;/math&gt;\s*$', '')"/>
 </xsl:function>
 <!-- An application of a Content MathML operator to expressions. -->
 <xsl:function name="f:apply" as="xs:string">
  <xsl:param name="op" as="xs:string"/>
  <xsl:param name="args" as="xs:string*"/>
  <xsl:sequence select="'&lt;math xmlns=&quot;' || $MML || '&quot;&gt;&lt;apply&gt;&lt;' || $op || '/&gt;'
    || string-join($args ! f:inner(.)) || '&lt;/apply&gt;&lt;/math&gt;'"/>
 </xsl:function>
 <!-- An expression with the fixed values and the chosen constants in place of their symbols. -->
 <xsl:function name="f:bind" as="xs:string">
  <xsl:param name="e" as="xs:string"/>
  <xsl:param name="vals" as="map(*)"/>
  <xsl:sequence select="fold-left(map:keys($vals), $e, fn($acc, $k) { toan:subst($acc, $k, $vals($k)) })"/>
 </xsl:function>
 <!-- The units, written with superscripts. -->
 <xsl:function name="f:units" as="xs:string">
  <xsl:param name="e" as="xs:string"/>
  <xsl:sequence select="toan:units($e, $units) => replace('\^-1', '⁻¹') => replace('\^-2', '⁻²') => replace('\^2', '²') => replace('\^3', '³')"/>
 </xsl:function>

 <!-- Presentation MathML of a TOAN result, as nodes in the math element; symbols such as v0 and
      Ek are written with a subscript. -->
 <xsl:function name="f:show" as="node()*">
  <xsl:param name="e" as="xs:string"/>
  <xsl:apply-templates select="parse-xml(toan:present($e))/*/node()" mode="pretty"/>
 </xsl:function>
 <xsl:template match="m:mi[matches(., '^[a-z]0$')]" mode="pretty" priority="3">
  <msub xmlns="http://www.w3.org/1998/Math/MathML"><mi>{substring(., 1, 1)}</mi><mn>0</mn></msub>
 </xsl:template>
 <xsl:template match="m:mi[matches(., '^[A-Z][a-z]$')]" mode="pretty" priority="2">
  <msub xmlns="http://www.w3.org/1998/Math/MathML"><mi>{substring(., 1, 1)}</mi><mi mathvariant="normal">{substring(., 2)}</mi></msub>
 </xsl:template>
 <xsl:template match="m:mo[. = '&#x2062;']" mode="pretty" priority="2"/>
 <!-- "+ (-1) x" and "+ -2" are written "− x" and "− 2"; a leading "(-1) x" is "−x". -->
 <xsl:template match="m:mo[. = '+'][following-sibling::*[1][self::m:mrow and matches(string(.), '^\(-[0-9]+\)$') or self::m:mn and starts-with(., '-')]]" mode="pretty" priority="3">
  <mo xmlns="http://www.w3.org/1998/Math/MathML">−</mo>
 </xsl:template>
 <xsl:template match="m:mrow[matches(string(.), '^\(-[0-9]+\)$')]" mode="pretty" priority="3">
  <xsl:variable name="k" select="replace(string(.), '[^0-9]', '')"/>
  <xsl:if test="not(preceding-sibling::*[1][self::m:mo and . = '+'])"><mo xmlns="http://www.w3.org/1998/Math/MathML">−</mo></xsl:if>
  <xsl:if test="$k != '1'"><mn xmlns="http://www.w3.org/1998/Math/MathML">{$k}</mn></xsl:if>
 </xsl:template>
 <xsl:template match="m:mn[starts-with(., '-')][preceding-sibling::*[1][self::m:mo and . = '+']]" mode="pretty" priority="3">
  <mn xmlns="http://www.w3.org/1998/Math/MathML">{substring(., 2)}</mn>
 </xsl:template>
 <xsl:template match="*" mode="pretty">
  <xsl:copy><xsl:copy-of select="@*"/><xsl:apply-templates mode="pretty"/></xsl:copy>
 </xsl:template>
 <xsl:template match="text()" mode="pretty"><xsl:copy/></xsl:template>

 <!-- A display formula: the nodes in a math element. -->
 <xsl:template name="math">
  <xsl:param name="nodes" as="node()*"/>
  <math xmlns="http://www.w3.org/1998/Math/MathML" display="block"><xsl:sequence select="$nodes"/></math>
 </xsl:template>

 <!-- The library and the formulas made from it. -->
 <xsl:variable name="A" select="serialize($root/formula[@id = 'A']/m:math)"/>
 <xsl:variable name="C" select="serialize($root/formula[@id = 'C']/m:math)"/>
 <xsl:variable name="D" select="serialize($root/formula[@id = 'D']/m:math)"/>
 <!-- B: the speed, the derivative of the height. -->
 <xsl:variable name="B" select="toan:diff($A, 't')"/>
 <!-- E: the energy, C with v = B plus D with h = A. Substituted, then multiplied out. -->
 <xsl:variable name="Ck" select="toan:subst($C, 'v', $B)"/>
 <xsl:variable name="Dp" select="toan:subst($D, 'h', $A)"/>
 <xsl:variable name="Esub" select="f:apply('plus', ($Ck, $Dp))"/>
 <xsl:variable name="E" select="toan:expand($Esub)"/>
 <xsl:variable name="CkExpanded" select="toan:expand($Ck)"/>
 <!-- The highest point (v = 0) and the landing (h = 0). -->
 <xsl:variable name="tPeak" select="toan:solve($B, '0', 't')"/>
 <xsl:variable name="tLand" select="toan:solve($A, '0', 't')"/>
 <!-- The heights at the first whole seconds, summed. -->
 <xsl:variable name="sum" select="$root/sum"/>
 <xsl:variable name="hk" select="toan:subst($A, 't', f:ci($sum/@index))"/>
 <xsl:variable name="hSum" select="toan:expand(toan:sum($hk, $sum/@index, xs:integer($sum/@from), xs:integer($sum/@to)))"/>

 <!-- Every combination of the constants: positions (1-based) of their values. -->
 <xsl:variable name="combos" as="xs:string*" select="
   fold-left($consts, '', fn($acc, $c) {
     for $a in $acc, $p in 1 to count(tokenize($c/@values, ' ')) return normalize-space($a || ' ' || $p) })"/>
 <xsl:variable name="default" as="xs:integer*" select="
   for $c in $consts return index-of(tokenize($c/@values, ' '), string($c/@default))[1]"/>

 <!-- The drawing for one combination. -->
 <xsl:variable name="data" as="map(*)*" select="
   for $c in $combos
   let $pos := tokenize($c, ' ') ! xs:integer(.)
   let $vals := map:merge((
     for $j in 1 to count($consts) return map { string($consts[$j]/@name): tokenize($consts[$j]/@values, ' ')[$pos[$j]] },
     for $x in $root/fixed return map { string($x/@name): string($x/@value) }))
   let $h := f:bind($A, $vals)
   let $tl := max(toan:solve($h, '0', 't') ! toan:approx(.))
   let $tlText := string(round($tl * 10000) div 10000)
   return map {
     'key': string-join($pos ! (. - 1), '-'),
     'default': deep-equal($pos, $default),
     'tl': $tl,
     'tp': toan:approx(f:bind($tPeak[1], $vals)),
     'hp': toan:approx(f:bind(toan:subst($A, 't', $tPeak[1]), $vals)),
     'h': toan:sample($h, 't', '0', $tlText, $n),
     'ek': toan:sample(f:bind($Ck, $vals), 't', '0', $tlText, $n),
     'ep': toan:sample(f:bind($Dp, $vals), 't', '0', $tlText, $n),
     'e': toan:approx(f:bind($E, $vals)) }"/>
 <xsl:variable name="eMax" select="max($data ! ?e)"/>

 <!-- Drawing coordinates. -->
 <xsl:variable name="L" select="40"/>
 <xsl:variable name="T" select="16"/>
 <xsl:variable name="PW" select="380"/>
 <xsl:variable name="PH" select="260"/>
 <xsl:variable name="t1" select="number($plot/@t-to)"/>
 <xsl:variable name="h1" select="number($plot/@h-to)"/>
 <xsl:function name="f:px" as="xs:double">
  <xsl:param name="t" as="xs:double"/>
  <xsl:sequence select="round(($L + $t * $PW div $t1) * 10) div 10"/>
 </xsl:function>
 <xsl:function name="f:py" as="xs:double">
  <xsl:param name="h" as="xs:double"/>
  <xsl:sequence select="round(($T + ($h1 - max((0, min(($h1, $h))))) * $PH div $h1) * 10) div 10"/>
 </xsl:function>
 <xsl:function name="f:ti" as="xs:double">
  <xsl:param name="d" as="map(*)"/>
  <xsl:param name="i" as="xs:integer"/>
  <xsl:sequence select="$i * $d?tl div $n"/>
 </xsl:function>
 <!-- Bar scales of a list of energies. -->
 <xsl:function name="f:scales" as="xs:string">
  <xsl:param name="es" as="xs:double*"/>
  <xsl:sequence select="string-join($es ! ('1 ' || round(max((0.001, . div $eMax)) * 1000) div 1000), ';')"/>
 </xsl:function>

 <xsl:template match="/ball-demo">
  <html lang="en">
   <head>
    <meta charset="utf-8"/>
    <meta name="viewport" content="width=device-width"/>
    <title>{@title}</title>
    <link rel="stylesheet" href="portfolio.css"/>
    <style>
     .forms {{ display: flex; flex-wrap: wrap; gap: 12px; }}
     .forms > div {{ flex: 1 1 260px; background: #ffffff; border: 1px solid #e6e2da; padding: 8px 10px; }}
     .forms h3 {{ font-size: 15px; margin: 0 0 4px; color: #5a6270; font-weight: normal; }}
     .formula {{ font-size: 21px; margin: 6px 0; overflow-x: auto; }}
     .units {{ font-size: 14px; color: #5a6270; }}
     .refused {{ font-size: 14px; color: #8a2a12; }}
     .drawing {{ width: 100%; max-width: 600px; background: #ffffff; border: 1px solid #e6e2da; }}
     .controls label {{ display: block; margin: 10px 0 2px; }}
     .controls input {{ width: 55%; max-width: 330px; vertical-align: middle; }}
     .controls button {{ font-size: 18px; min-width: 40px; min-height: 36px; }}
     /* Until this engine lays out MathML (issue 1593 names the session), these rules draw
        superscripts, subscripts, fractions, roots and sums. Only this browser makes this page:
        other browsers do not run XSLT 4.0. Remove them when MathML layout lands. */
     .formula math {{ display: flex; flex-wrap: nowrap; align-items: center; white-space: nowrap; }}
     .formula math > * {{ flex-shrink: 0; }}
     .formula math > mrow {{ display: inline-flex; flex-wrap: nowrap; align-items: center; }}
     .formula math > mrow > * {{ flex-shrink: 0; }}
     .formula mi {{ font-style: italic; }}
     .formula msup > :last-child {{ vertical-align: super; font-size: 70%; }}
     .formula msub > :last-child {{ vertical-align: sub; font-size: 70%; }}
     .formula mfrac {{ display: inline-flex; flex-direction: column; vertical-align: middle; text-align: center; margin: 0 3px; }}
     .formula mfrac > * {{ display: block; font-size: 85%; }}
     .formula mfrac > :first-child {{ border-bottom: 1px solid currentColor; padding: 0 2px; }}
     .formula msqrt {{ display: inline-block; border-top: 1px solid currentColor; border-left: 1px solid currentColor; padding: 0 2px 0 4px; margin-left: 2px; }}
     .formula munderover {{ display: inline-flex; flex-direction: column; vertical-align: middle; text-align: center; margin-right: 3px; }}
     .formula munderover > * {{ display: block; font-size: 65%; }}
     .formula munderover > :first-child {{ order: 2; font-size: 140%; }}
     .formula munderover > :nth-child(2) {{ order: 3; }}
     .formula munderover > :nth-child(3) {{ order: 1; }}
    </style>
   </head>
   <body>
    <nav class="trail"><a href="index.html">Portfolio</a><xsl:text> </xsl:text><a href="evidence.html">How the pages were checked</a></nav>
    <p class="part">Part 3. Built into the browser</p>
    <h1>{@title}</h1>
    <p class="claim">This page is an XML file with three formulas of a thrown ball and their units. The
     browser runs an XSLT 4.0 stylesheet that calls its built-in computer algebra: it differentiates,
     substitutes one formula into another, multiplies out, checks the units and solves equations,
     with exact fractions. The formulas below and the drawing are its results.</p>

    <h2>The library</h2>
    <div class="forms">
     <xsl:for-each select="formula">
      <xsl:variable name="e" select="serialize(m:math)"/>
      <div><h3>{@name}</h3>
       <div class="formula"><xsl:call-template name="math"><xsl:with-param name="nodes" select="(f:show(f:ci(@symbol)), f:mo('='), f:show($e))"/></xsl:call-template></div>
       <p class="units">Units: {f:units($e)}</p></div>
     </xsl:for-each>
    </div>

    <h2>Speed: the derivative of the height</h2>
    <div class="formula"><xsl:call-template name="math"><xsl:with-param name="nodes" select="(
      f:show(f:ci('v')), f:mo('='), f:ddt(), f:fence(f:show($A)), f:mo('='), f:show($B))"/></xsl:call-template></div>
    <p class="units">Units: {f:units($B)}</p>

    <h2>Energy: two formulas combined, then simplified</h2>
    <p>Put the speed into the kinetic energy and the height into the potential energy, and add them.
     Multiplied out, every term with <i>t</i> cancels: the energy of the ball does not change while it
     flies.</p>
    <div class="forms">
     <div><h3>From the library</h3>
      <div class="formula"><xsl:call-template name="math"><xsl:with-param name="nodes" select="(
        f:show(f:ci('E')), f:mo('='), f:show(f:ci('Ek')), f:mo('+'), f:show(f:ci('Ep')))"/></xsl:call-template></div></div>
     <div><h3>Substituted</h3>
      <div class="formula"><xsl:call-template name="math"><xsl:with-param name="nodes" select="(f:show(f:ci('E')), f:mo('='), f:show($Esub))"/></xsl:call-template></div></div>
     <div><h3>Simplified</h3>
      <div class="formula"><xsl:call-template name="math"><xsl:with-param name="nodes" select="(f:show(f:ci('E')), f:mo('='), f:show($E))"/></xsl:call-template></div>
      <p class="units">Units: {f:units($E)}</p></div>
    </div>

    <h2>Kinetic energy over time: a formula that grows</h2>
    <div class="forms">
     <div><h3>Substituted</h3>
      <div class="formula"><xsl:call-template name="math"><xsl:with-param name="nodes" select="(f:show(f:ci('Ek')), f:mo('='), f:show($Ck))"/></xsl:call-template></div></div>
     <div><h3>Multiplied out</h3>
      <div class="formula"><xsl:call-template name="math"><xsl:with-param name="nodes" select="(f:show(f:ci('Ek')), f:mo('='), f:show($CkExpanded))"/></xsl:call-template></div></div>
    </div>

    <h2>Two equations solved</h2>
    <p>The highest point, where the speed is zero:</p>
    <div class="formula"><xsl:call-template name="math"><xsl:with-param name="nodes" select="(f:show($B), f:mo('='), f:mn('0'), f:mo(','), f:show(f:ci('t')), f:mo('='), f:show($tPeak[1]))"/></xsl:call-template></div>
    <p>The landing, where the height is zero. The equation has degree 2, so it has two answers; the ball
     lands at the later one.</p>
    <div class="formula"><xsl:call-template name="math"><xsl:with-param name="nodes" select="(f:show($A), f:mo('='), f:mn('0'))"/></xsl:call-template></div>
    <xsl:for-each select="$tLand">
     <div class="formula"><xsl:call-template name="math"><xsl:with-param name="nodes" select="(f:show(f:ci('t')), f:mo('='), f:show(.))"/></xsl:call-template></div>
    </xsl:for-each>

    <h2>A sum</h2>
    <p>The heights at the first whole seconds, added:</p>
    <div class="formula"><xsl:call-template name="math"><xsl:with-param name="nodes" select="(f:sigma($sum), f:fence(f:show($hk)), f:mo('='), f:show($hSum))"/></xsl:call-template></div>

    <h2>Units that do not match</h2>
    <xsl:variable name="bad" select="f:apply('plus', ($C, f:ci('h')))"/>
    <div class="formula"><xsl:call-template name="math"><xsl:with-param name="nodes" select="(f:show(f:ci('Ek')), f:mo('+'), f:show(f:ci('h')))"/></xsl:call-template></div>
    <xsl:try>
     <p class="units">Units: {f:units($bad)}</p>
     <xsl:catch><p class="refused">Refused by the units check: {$err:description}</p></xsl:catch>
    </xsl:try>

    <h2>The flight</h2>
    <div class="controls">
     <xsl:for-each select="$consts">
      <xsl:variable name="i" select="position()"/>
      <xsl:variable name="vals" select="tokenize(@values, ' ')"/>
      <label for="in-{@name}">{@label}: <output id="out-{@name}">{@default}</output></label>
      <button type="button" id="dn-{@name}" aria-label="smaller">−</button><xsl:text> </xsl:text>
      <input type="range" id="in-{@name}" min="0" max="{count($vals) - 1}" step="1"
       value="{$default[$i] - 1}" data-values="{@values}"/><xsl:text> </xsl:text>
      <button type="button" id="up-{@name}" aria-label="larger">+</button>
     </xsl:for-each>
    </div>
    <svg class="drawing" viewBox="0 0 600 310" xmlns="http://www.w3.org/2000/svg" role="img" aria-label="The flight of the ball and its energies">
     <rect x="{$L}" y="{$T}" width="{$PW}" height="{$PH}" fill="#fbfaf7" stroke="#d8d3c8"/>
     <line x1="{$L}" y1="{$T + $PH}" x2="{$L + $PW}" y2="{$T + $PH}" stroke="#8a8478"/>
     <text x="{$L + $PW}" y="{$T + $PH + 18}" font-size="13" text-anchor="end" fill="#5a6270">time</text>
     <text x="{$L - 6}" y="{$T + 12}" font-size="13" text-anchor="end" fill="#5a6270">h</text>
     <text x="480" y="{$T + $PH + 18}" font-size="13" text-anchor="middle" fill="#1a4fa0">Ek</text>
     <text x="525" y="{$T + $PH + 18}" font-size="13" text-anchor="middle" fill="#b0461e">Ep</text>
     <text x="570" y="{$T + $PH + 18}" font-size="13" text-anchor="middle" fill="#3d7a3a">E</text>
     <xsl:for-each select="$data">
      <xsl:variable name="d" select="."/>
      <xsl:variable name="pts" select="for $i in 0 to $n return f:px(f:ti($d, $i)) || ',' || f:py($d?h[$i + 1])"/>
      <xsl:variable name="dur" select="string(round($d?tl * 100) div 100) || 's'"/>
      <g id="plot-{?key}" display="{if (?default) then 'inline' else 'none'}">
       <polyline points="{$pts}" fill="none" stroke="#1a4fa0" stroke-width="2.5"/>
       <circle cx="{f:px($d?tp)}" cy="{f:py($d?hp)}" r="4" fill="none" stroke="#5a6270"/>
       <circle cx="{f:px($d?tl)}" cy="{f:py(0)}" r="4" fill="none" stroke="#5a6270"/>
       <g>
        <circle cx="0" cy="0" r="9" fill="#e0a526" stroke="#8a5a00"/>
        <animateTransform attributeName="transform" type="translate" values="{string-join($pts, ';')}" dur="{$dur}" repeatCount="indefinite"/>
       </g>
       <g transform="translate(462,{$T + $PH})"><g>
        <rect x="0" y="{-$PH}" width="36" height="{$PH}" fill="#1a4fa0"/>
        <animateTransform attributeName="transform" type="scale" values="{f:scales($d?ek)}" dur="{$dur}" repeatCount="indefinite"/>
       </g></g>
       <g transform="translate(507,{$T + $PH})"><g>
        <rect x="0" y="{-$PH}" width="36" height="{$PH}" fill="#b0461e"/>
        <animateTransform attributeName="transform" type="scale" values="{f:scales($d?ep)}" dur="{$dur}" repeatCount="indefinite"/>
       </g></g>
       <g transform="translate(552,{$T + $PH}) scale(1,{round($d?e div $eMax * 1000) div 1000})">
        <rect x="0" y="{-$PH}" width="36" height="{$PH}" fill="#3d7a3a"/>
       </g>
      </g>
     </xsl:for-each>
    </svg>
    <p class="units">The ball's height over time, with the highest point and the landing marked; the bars are
     its kinetic energy, its potential energy and their sum, which stays level.</p>

    <h2>How the page is made</h2>
    <ul>
     <li>The XML file holds the three library formulas as Content MathML, the units of each symbol and
      the values of the constants.</li>
     <li>The XSLT 4.0 stylesheet calls the browser's computer algebra (<code>toan:diff</code>,
      <code>toan:subst</code>, <code>toan:expand</code>, <code>toan:units</code>, <code>toan:solve</code>,
      <code>toan:sum</code>), and <code>toan:present</code> gives each formula as Presentation MathML.</li>
     <li>The drawing is SVG; the ball and the bars move with <code>animateTransform</code>.</li>
     <li>The page script only chooses which of the prepared drawings is shown.</li>
    </ul>
    <p>Source: <a href="09-equation.xsl">09-equation.xsl</a>, <a href="09-equation.xml">09-equation.xml</a>.</p>
    <div class="limit"><b>Known limits.</b> The computer algebra solves equations of degree 1 and 2 only,
     does not integrate or factor, and gives a sum only between number bounds
     (<a href="https://github.com/danbri/factoidal-core/issues/1594">issue 1594</a>). A formula is not yet
     edited by hand on the page (<a href="https://github.com/danbri/factoidal-core/issues/1595">issue 1595</a>).
     This browser draws a range input as an empty box that takes no drag or arrow key yet, so each one
     has − and + buttons (<a href="https://github.com/danbri/factoidal-core/issues/1603">issue 1603</a>).</div>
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
       document.getElementById("plot-" + key).setAttribute("display", "inline");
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

 <!-- Small pieces of Presentation MathML. -->
 <xsl:function name="f:mo" as="element()">
  <xsl:param name="s" as="xs:string"/>
  <mo xmlns="http://www.w3.org/1998/Math/MathML">{$s}</mo>
 </xsl:function>
 <xsl:function name="f:mn" as="element()">
  <xsl:param name="s" as="xs:string"/>
  <mn xmlns="http://www.w3.org/1998/Math/MathML">{$s}</mn>
 </xsl:function>
 <xsl:function name="f:fence" as="element()">
  <xsl:param name="nodes" as="node()*"/>
  <mrow xmlns="http://www.w3.org/1998/Math/MathML"><mo>(</mo><xsl:sequence select="$nodes"/><mo>)</mo></mrow>
 </xsl:function>
 <!-- d/dt -->
 <xsl:function name="f:ddt" as="element()">
  <mfrac xmlns="http://www.w3.org/1998/Math/MathML"><mi mathvariant="normal">d</mi><mrow><mi mathvariant="normal">d</mi><mi>t</mi></mrow></mfrac>
 </xsl:function>
 <!-- Σ with its bounds. -->
 <xsl:function name="f:sigma" as="element()">
  <xsl:param name="s" as="element()"/>
  <munderover xmlns="http://www.w3.org/1998/Math/MathML"><mo>Σ</mo><mrow><mi>{$s/@index}</mi><mo>=</mo><mn>{$s/@from}</mn></mrow><mn>{$s/@to}</mn></munderover>
 </xsl:function>
</xsl:stylesheet>
