<?xml version="1.0" encoding="UTF-8"?>
<!-- Portfolio page: an XSLT 4.0 stylesheet run by the browser. It reads 06-xslt4.xml (the
     standards that the portfolio pages show) and writes the HTML page. -->
<xsl:stylesheet version="4.0" xmlns:xsl="http://www.w3.org/1999/XSL/Transform"
 xmlns:xs="http://www.w3.org/2001/XMLSchema" xmlns:map="http://www.w3.org/2005/xpath-functions/map"
 xmlns:f="urn:foafnaut:portfolio" exclude-result-prefixes="#all" expand-text="yes">
 <xsl:output method="html"/>

 <!-- 4.0: map:build groups the standards into a map, one key for each body that publishes them. -->
 <xsl:variable name="by-body" select="map:build(/portfolio/standard, fn { @by })"/>

 <!-- 3.0: a function declared in the stylesheet. -->
 <xsl:function name="f:pages" as="xs:string">
  <xsl:param name="items" as="element()*"/>
  <xsl:sequence select="distinct-values($items ! string(@title)) => string-join(', ')"/>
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
    <nav class="trail"><a href="index.html">Portfolio</a><xsl:text> </xsl:text><a href="evidence.html">How the pages were checked</a></nav>
    <p class="part">Part 3. What no other browser has</p>
    <h1>XSLT 4.0 in the browser</h1>
    <p class="claim">This page is an XML file. The browser makes this HTML page from it by running an
     XSLT 4.0 stylesheet. Other browsers implement XSLT 1.0 at most, and Chrome no longer runs XSLT.</p>
    <p>The XML file lists the standards that the portfolio pages show. The stylesheet groups them by the
     body that publishes them and writes the list below.</p>

    <!-- 4.0: the keys of a map keep the order in which they were added; sort them by name. -->
    <xsl:for-each select="sort(map:keys($by-body))">
     <xsl:variable name="body" select="."/>
     <h2>{$body}</h2>
     <ul>
      <!-- 3.0: the simple map operator; 4.0: the arrow operator => in f:pages. -->
      <xsl:for-each-group select="$by-body($body)" group-by="@name">
       <li><a href="{@href}">{@name}</a><br/><span class="sub">Shown on: {f:pages(current-group())}</span></li>
      </xsl:for-each-group>
     </ul>
    </xsl:for-each>

    <h2>How the stylesheet does it</h2>
    <ul>
     <li><code>map:build(/portfolio/standard, fn {{ @by }})</code>: group items into a map with a key function.</li>
     <li><code>sort(map:keys($by-body))</code>: the keys of the map, in order.</li>
     <li><code>distinct-values($items ! string(@title)) => string-join(', ')</code>: the simple map and arrow operators.</li>
     <li>Text value templates (<code>expand-text="yes"</code>): <code>{{$body}}</code> in plain text.</li>
    </ul>
    <p>Source: <a href="06-xslt4.xsl">06-xslt4.xsl</a>, <a href="06-xslt4.xml">06-xslt4.xml</a>.</p>

    <xsl:if test="chrome/@picture">
     <h2>The same file in Chrome</h2>
     <div class="figure"><img src="{chrome/@picture}" alt="Chrome's picture of 06-xslt4.xml" style="width:100%"/>
      <p class="caption">Chrome shows a notice that it does not support XSLT, and the XML text.</p></div>
    </xsl:if>
    <nav class="next"><a href="index.html">Portfolio</a><xsl:text> </xsl:text><a href="evidence.html">How the pages were checked</a></nav>
   </body>
  </html>
 </xsl:template>
</xsl:stylesheet>
