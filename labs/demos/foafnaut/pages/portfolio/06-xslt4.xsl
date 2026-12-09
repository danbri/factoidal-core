<?xml version="1.0" encoding="UTF-8"?>
<!-- Portfolio page 3d: an XSLT 4.0 stylesheet run by the browser. It reads the data of
     06-xslt4.xml and writes the HTML page. Features of XSLT 4.0 and XPath 4.0 that XSLT 1.0
     does not have are marked "4.0" in the comments. -->
<xsl:stylesheet version="4.0" xmlns:xsl="http://www.w3.org/1999/XSL/Transform"
 xmlns:xs="http://www.w3.org/2001/XMLSchema" xmlns:map="http://www.w3.org/2005/xpath-functions/map"
 xmlns:array="http://www.w3.org/2005/xpath-functions/array" xmlns:f="urn:foafnaut:portfolio"
 exclude-result-prefixes="#all" expand-text="yes">
 <xsl:output method="html"/>

 <!-- 4.0: a map literal, with keys in insertion order. -->
 <xsl:variable name="names" select="map { 'ours': 'Foafnaut', 'chrome': 'Chrome', 'firefox': 'Firefox', 'safari': 'Safari' }"/>
 <xsl:variable name="colours" select="map { 'ours': '#1f4fa8', 'chrome': '#8a8f99', 'firefox': '#b5651d', 'safari': '#3d8a6b' }"/>

 <!-- 3.0: a function declared in the stylesheet. -->
 <xsl:function name="f:share" as="xs:double">
  <xsl:param name="dir" as="element()"/>
  <xsl:param name="who" as="xs:string"/>
  <xsl:sequence select="xs:double($dir/@*[local-name() = $who]) div xs:double($dir/@subtests) * 100"/>
 </xsl:function>

 <xsl:template match="/portfolio">
  <html lang="en">
   <head>
    <meta charset="utf-8"/>
    <meta name="viewport" content="width=device-width"/>
    <title>XSLT 4.0 in the browser</title>
    <link rel="stylesheet" href="portfolio.css"/>
   </head>
   <body>
    <nav class="trail"><a href="index.html">Portfolio</a><xsl:text> </xsl:text><a href="evidence.html">All claims and evidence</a></nav>
    <p class="part">Part 3. What no other browser has</p>
    <h1>XSLT 4.0 in the browser</h1>
    <p class="claim">This page is an XML file, and the browser makes this HTML from it by running an
     XSLT 4.0 stylesheet. On the XSLT 4.0 test suite of the W3C QT4 Community Group the browser's engine
     passes {format-number(xsltsuite/@pass, '#,###')} of {format-number(xsltsuite/@total, '#,###')} tests.
     Other browsers implement XSLT 1.0 at most; Chrome {tokenize(check/@chrome-version, '\.')[1]} does not
     run XSLT (picture below).</p>
    <p>The table below is made by the stylesheet from the data in the XML file: the Web Platform
     Tests results of the run of {run/@date}, the same data as on the first page of the portfolio.</p>

    <h2>Web Platform Tests, by directory</h2>
    <!-- 4.0: sort with a key function given by an inline function, fn { }. -->
    <xsl:variable name="dirs" select="sort(dir, (), fn { -xs:integer(@subtests) })"/>
    <table class="data small">
     <tr><th>Directory</th><xsl:for-each select="map:keys($names)"><th class="n">{$names(.)}</th></xsl:for-each></tr>
     <xsl:for-each select="$dirs">
      <xsl:variable name="d" select="."/>
      <!-- 3.0: the simple map operator ! applies an expression to each item. -->
      <xsl:variable name="shares" select="map:keys($names) ! round(f:share($d, .), 1)"/>
      <tr>
       <td>{@label}<br/><span class="sub">{format-number(@subtests, '#,###')}</span></td>
       <xsl:for-each select="$shares">
        <td class="n">
         <xsl:if test=". = max($shares)"><xsl:attribute name="style">font-weight:bold</xsl:attribute></xsl:if>
         {format-number(., '0.0')}%</td>
       </xsl:for-each>
      </tr>
     </xsl:for-each>
    </table>
    <p class="caption">Share of the subtests that Chrome reports, as on page 1. The highest share in each row is bold.</p>

    <h2>Where this browser is ahead</h2>
    <!-- 3.0: let in a predicate; 4.0: the arrow operator => in the text below. -->
    <xsl:variable name="ahead" select="$dirs[let $d := . return f:share($d, 'ours') ge max(('chrome', 'firefox', 'safari') ! f:share($d, .))]"/>
    <p>In {count($ahead)} of {count($dirs)} directories this browser's share is the highest of the four:
     {($ahead ! string(@label)) => string-join(', ')}.</p>

    <h2>How the stylesheet does it</h2>
    <ul>
     <li>A map literal (<code>map {{ 'ours': 'Foafnaut', … }}</code>) for the column names and colours.</li>
     <li><code>sort(dir, (), fn {{ -xs:integer(@subtests) }})</code>: sort by a key given as an inline function.</li>
     <li><code>map:keys($names) ! f:share($d, .)</code>: a function of the stylesheet applied to each key.</li>
     <li><code>$dirs[let $d := . return …]</code>: a variable bound inside a predicate.</li>
     <li>Text value templates (<code>expand-text="yes"</code>): <code>{{format-number(., '0.0')}}%</code> in plain text.</li>
     <li><code>$ahead ! string(@label) => string-join(', ')</code>: the simple map and arrow operators.</li>
    </ul>
    <p>Source: <a href="06-xslt4.xsl">06-xslt4.xsl</a>, <a href="06-xslt4.xml">06-xslt4.xml</a>.</p>

    <div class="evidence">
     <h2>Evidence</h2>
     <p>XSLT 4.0 suite: {xsltsuite/@suite}: {format-number(xsltsuite/@pass, '#,###')} pass,
      {format-number(xsltsuite/@fail, '#,###')} fail, {format-number(xsltsuite/@unsupported, '#,###')} not supported,
      of {format-number(xsltsuite/@total, '#,###')}; measured {xsltsuite/@date} at commit <code>{xsltsuite/@commit}</code>
      (<a href="{xsltsuite/@record}">record</a>).</p>
     <p>WPT run <code>{run/@id}</code>, engine commit <code>{run/@engine}</code>.</p>
     <p>The page was drawn on Linux by the browser's native engine at commit <code>{check/@engine}</code>, with no
      script error. Chrome's picture of the same XML file is below.</p>
     <xsl:if test="check/@chrome-picture">
      <div class="figure"><img src="{check/@chrome-picture}" alt="Chrome's picture of 06-xslt4.xml" style="width:100%"/>
       <p class="caption">Chrome {check/@chrome-version}, the same file: {check/@chrome-result}</p></div>
     </xsl:if>
    </div>
    <nav class="next"><a href="index.html">Portfolio</a><xsl:text> </xsl:text><a href="evidence.html">All claims and evidence</a></nav>
   </body>
  </html>
 </xsl:template>
</xsl:stylesheet>
