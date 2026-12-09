import WebShell
import WebShowcase
import L4Factoidal.XML.Encoding
import L4Factoidal.XML.NamespaceView
import L4Factoidal.Net.Navigation
import L4Factoidal.JSON.Parser
import L4Factoidal.JSON.Serialize
import L4Factoidal.WHATWG.Base64

/-! The feeds of the new tab page (owner, 2026-12-08, verbatim: "Also we need a start page - i
can't watch that animation every time we browse. Maybe rss feeds widget in new tabs page?").
Design record: docs/designissues/2026-12-08-foafnaut-start-page-feeds.md.

Lean decides all of it; the host moves bytes:

* Parse: RSS 2.0 (`rss/channel/item`: `title`, `link`, `pubDate`) and Atom 1.0 (RFC 4287:
  `feed/entry` in the namespace `http://www.w3.org/2005/Atom`: `title`, `link` with no `rel` or
  `rel="alternate"`, `updated` or `published`), with the repository's XML 1.0 parser
  (`XML.parseXMLBytes`: the encoding from the bytes, §4.3.3) and its namespace layer
  (`XML.namespaceView`). A document that is neither is refused with a reason.
* Fetch: each feed URL is a top-level `GET` of `Net.Navigation` (`start`, `answer`): the scheme,
  special-purpose address, DNS pin and redirect rules of page loads (`Net.PageFetch`), with no
  cookie (`omitCredentials`). The sync state that goes to the host and back is the list of the
  answer heads of the feed in progress; each step replays them from `Navigation.start`, so no
  transfer record is serialised.
* Show: the newest `itemsShown` items of each feed (title as a link, source, date), and a state
  line `NAME: not reachable (HTTP 404)` for a feed whose last fetch failed. The last good items stay
  in the profile's cache (`WebState.feedCachePath`), so the page draws at once.

The list of feeds is a profile resource (`WebState.feedsPath`, JSON-LD) that goes to a remote pod
with bookmarks and history; the cache is local (`WebState.syncs`). -/
namespace WebFeeds
open L4Factoidal
open L4Factoidal.JSON (Json)

/-! ## Limits -/

/-- Items of a feed kept in the cache and shown on the new tab page. -/
def itemsShown : Nat := 5
/-- Feeds in the list, at most. -/
def maxFeeds : Nat := 20
/-- Characters of a title or a feed name that are kept. -/
def maxText : Nat := 200
/-- Characters of a feed URL. -/
def maxUrl : Nat := 2048
/-- A feed is fetched again after this many ms (30 minutes), after a failure too. -/
def refreshAfter : Nat := 1800000
/-- Hops (DNS lookups and redirects) of one feed, at most. -/
def maxHops : Nat := 48

/-- The default feeds (coordinator's choice, 2026-12-08; the owner can change it in Settings):
the W3C news feed (RSS 2.0) and the Hacker News front page (RSS 2.0, hnrss.org). -/
def defaults : List (String × String) :=
  [("https://www.w3.org/news/feed/", "W3C News"), ("https://hnrss.org/frontpage", "Hacker News")]

/-! ## Text -/

def collapse (s : String) : String :=
  " ".intercalate ((s.split (fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r')).toList.map
    (·.toString) |>.filter (!·.isEmpty))

def clip (s : String) : String :=
  let t := collapse s
  if t.length ≤ maxText then t else (String.ofList (t.toList.take (maxText - 1))) ++ "…"

/-- The text after `&#` of a character reference: the character and the rest, or the text kept. -/
def charRef (p : String) : String :=
  match p.splitOn ";" with
  | ref :: tail =>
    let hex := ref.startsWith "x" || ref.startsWith "X"
    let n : Option Nat := if hex then
        (ref.drop 1).toString.toList.foldl (fun (acc : Option Nat) (c : Char) =>
          acc.bind fun a => if c.isDigit then some (a * 16 + (c.toNat - 48))
            else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (a * 16 + (c.toLower.toNat - 87)) else none) (some 0)
      else ref.toNat?
    match n with
    | some cp =>
      if cp > 0 && cp < 0x110000 && !(0xD800 ≤ cp && cp < 0xE000) && ref.length > (if hex then 1 else 0)
      then String.singleton (Char.ofNat cp) ++ ";".intercalate tail else "&#" ++ p
    | none => "&#" ++ p
  | [] => "&#" ++ p

/-- The text of a title of type `html` (RFC 4287 §3.1.1.2): markup removed, the five entities of
XML and decimal or hexadecimal character references decoded. -/
def htmlText (s : String) : String :=
  let rec strip : List Char → Bool → List Char → List Char
    | [], _, acc => acc.reverse
    | '<' :: cs, _, acc => strip cs true acc
    | '>' :: cs, true, acc => strip cs false (' ' :: acc)
    | c :: cs, inTag, acc => strip cs inTag (if inTag then acc else c :: acc)
  let text := String.ofList (strip s.toList false [])
  let named := [("&lt;", "<"), ("&gt;", ">"), ("&quot;", "\""), ("&#39;", "'"), ("&apos;", "'"),
    ("&nbsp;", " ")]
  let text := named.foldl (fun t (k, v) => t.replace k v) text
  let decoded := match text.splitOn "&#" with
    | [] => ""
    | first :: rest => first ++ String.join (rest.map charRef)
  decoded.replace "&amp;" "&"

#guard htmlText "A &lt;b&gt; <em>x</em> &amp;amp; &#233;&#x41;" == "A <b>  x  &amp; éA"

def escape (s : String) : String :=
  s.foldl (fun out c => match c with
    | '&' => out ++ "&amp;" | '<' => out ++ "&lt;" | '>' => out ++ "&gt;"
    | '"' => out ++ "&quot;" | '\'' => out ++ "&#39;" | c => out.push c) ""

/-! ## Dates -/

private def digits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

private def pad2 (n : Nat) : String := if n < 10 then "0" ++ toString n else toString n

/-- The day of an RFC 3339 date-time (Atom `updated`, `published`): `YYYY-MM-DD`, else "". -/
def rfc3339Day (s : String) : String :=
  let t := s.trimAscii.toString
  let day := String.ofList (t.toList.take 10)
  match day.splitOn "-" with
  | [y, m, d] => if y.length == 4 && m.length == 2 && d.length == 2 && digits y && digits m && digits d
      then day else ""
  | _ => ""

private def months : List String :=
  ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"]

/-- The day of an RFC 822 date as RSS 2.0 uses it (`pubDate`, RFC 822 §5 with four-digit years
allowed): `Mon, 08 Dec 2026 10:00:00 +0000` gives `2026-12-08`, else "". -/
def rfc822Day (s : String) : String :=
  let words := (s.split (fun c => c == ' ' || c == ',' || c == '\t')).toList.map (·.toString) |>.filter (!·.isEmpty)
  let words := match words with
    | w :: rest => if w.length == 3 && w.all Char.isAlpha then rest else words
    | [] => []
  match words with
  | d :: m :: y :: _ =>
    let month := (months.findIdx? (· == (String.ofList (m.toList.take 3)).toLower)).map (· + 1)
    match d.toNat?, month, y.toNat? with
    | some day, some mo, some year =>
      let year := if y.length == 2 then (if year < 70 then 2000 + year else 1900 + year) else year
      if 1 ≤ day && day ≤ 31 && year ≥ 1000 && year ≤ 9999 then s!"{year}-{pad2 mo}-{pad2 day}" else ""
    | _, _, _ => ""
  | _ => ""

#guard rfc822Day "Mon, 08 Dec 2026 10:00:00 +0000" == "2026-12-08"
#guard rfc822Day "8 Dec 26 10:00 GMT" == "2026-12-08"
#guard rfc822Day "yesterday" == ""
#guard rfc3339Day "2026-12-07T09:30:00Z" == "2026-12-07" && rfc3339Day "2026-1-7" == ""

/-! ## The feed document -/

structure Item where
  title : String
  link : String := ""
  date : String := ""
  deriving BEq, Repr, Inhabited

structure Feed where
  title : String := ""
  items : List Item := []
  deriving BEq, Repr, Inhabited

def atomNs : String := "http://www.w3.org/2005/Atom"

/-- The element children of a node with their expanded names. -/
def elements : XML.NamespaceNode → List XML.NamespaceNode
  | .element _ _ cs => cs.filter fun | .element .. => true | _ => false
  | .other _ => []

def isNamed (ns : Option String) (local_ : String) : XML.NamespaceNode → Bool
  | .element n _ _ => n.namespace_ == ns && n.localPart == local_
  | .other _ => false

def attr (name : String) : XML.NamespaceNode → String
  | .element _ attrs _ => ((attrs.find? fun a => a.name.namespace_.isNone && a.name.localPart == name).map (·.value)).getD ""
  | .other _ => ""

/-- The character data of a node and its descendants in document order: a loop over a work list,
at most `fuel` nodes (a feed has far fewer). -/
def textLoop : Nat → List XML.NamespaceNode → String → String
  | 0, _, acc => acc
  | _, [], acc => acc
  | f + 1, .other (.text t) :: rest, acc => textLoop f rest (acc ++ t)
  | f + 1, .other (.cdata t) :: rest, acc => textLoop f rest (acc ++ t)
  | f + 1, .other _ :: rest, acc => textLoop f rest acc
  | f + 1, .element _ _ cs :: rest, acc => textLoop f (cs ++ rest) acc

def textOf (n : XML.NamespaceNode) : String := textLoop 100000 [n] ""

def child (ns : Option String) (name : String) (n : XML.NamespaceNode) : Option XML.NamespaceNode :=
  (elements n).find? (isNamed ns name)

def childText (ns : Option String) (name : String) (n : XML.NamespaceNode) : String :=
  ((child ns name n).map textOf).getD ""

/-- A link that the page may show: an absolute `http` or `https` URL, after resolution against
the feed's URL; else "". -/
def safeLink (base href : String) : String :=
  let href := href.trimAscii.toString
  if href.isEmpty then "" else
  match WHATWG.URL.parseUrl href (if base.isEmpty then none else some base) with
  | some u => if (u.scheme == "http" || u.scheme == "https") && u.href.length ≤ maxUrl then u.href else ""
  | none => ""

/-- Newest first by day, keeping the document order of items of the same day; items with no
day after those with one. -/
def newestFirst (items : List Item) : List Item :=
  items.mergeSort fun a b => decide (b.date ≤ a.date)

def rssItem (base : String) (n : XML.NamespaceNode) : Item :=
  { title := clip (htmlText (childText none "title" n)), link := safeLink base (childText none "link" n),
    date := rfc822Day (childText none "pubDate" n) }

def atomTitle (n : XML.NamespaceNode) : String :=
  match child (some atomNs) "title" n with
  | some t => if attr "type" t == "html" then clip (htmlText (textOf t)) else clip (textOf t)
  | none => ""

def atomItem (base : String) (n : XML.NamespaceNode) : Item :=
  let links := (elements n).filter (isNamed (some atomNs) "link")
  let alternate := links.find? fun l => attr "rel" l == "" || attr "rel" l == "alternate"
  let day := rfc3339Day (childText (some atomNs) "updated" n)
  { title := atomTitle n, link := safeLink base ((alternate.map (attr "href")).getD ""),
    date := if day.isEmpty then rfc3339Day (childText (some atomNs) "published" n) else day }

/-- The feed of a namespace-resolved document element. -/
def ofRoot (base : String) (root : XML.NamespaceNode) : Except String Feed :=
  if isNamed none "rss" root then
    match child none "channel" root with
    | some ch =>
      let items := ((elements ch).filter (isNamed none "item")).map (rssItem base)
      .ok { title := clip (childText none "title" ch),
            items := ((newestFirst items).filter (!·.title.isEmpty)).take itemsShown }
    | none => .error "not a feed: an RSS document with no channel"
  else if isNamed (some atomNs) "feed" root then
    let items := ((elements root).filter (isNamed (some atomNs) "entry")).map (atomItem base)
    .ok { title := atomTitle root, items := ((newestFirst items).filter (!·.title.isEmpty)).take itemsShown }
  else .error "not a feed: neither RSS 2.0 nor Atom 1.0"

/-- The feed in the bytes of a response from `base`. -/
def parse (base : String) (bytes : ByteArray) : Except String Feed := do
  let d ← (XML.parseXMLBytes bytes).mapError fun e => s!"not a feed: XML error at {e.position}: {e.message}"
  if !d.namespaceWellFormed then throw "not a feed: XML namespace error"
  match XML.namespaceView ((d.decl.map (·.version)).getD "1.0") XML.initialScope d.root with
  | some root => ofRoot base root
  | none => throw "not a feed: XML namespace error"

def parseText (base text : String) : Except String Feed := parse base text.toUTF8

/-! ### Fixtures -/

def rssFixture : String :=
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<rss version=\"2.0\"><channel><title>W3C News</title>" ++
  "<link>https://www.w3.org/</link><description>News</description>" ++
  "<item><title>Older &amp; wiser</title><link>https://www.w3.org/news/a/</link><pubDate>Fri, 05 Dec 2026 09:00:00 +0000</pubDate></item>" ++
  "<item><title><![CDATA[CSS <b>news</b>]]></title><link>/news/b/</link><pubDate>Mon, 08 Dec 2026 10:00:00 +0000</pubDate></item>" ++
  "<item><title>Script link</title><link>javascript:alert(1)</link></item>" ++
  "</channel></rss>"

def atomFixture : String :=
  "<?xml version=\"1.0\" encoding=\"utf-8\"?>\n<feed xmlns=\"http://www.w3.org/2005/Atom\"><title type=\"text\">Example Atom</title>" ++
  "<entry><title type=\"html\">A &amp;lt;tag&amp;gt; title</title><link rel=\"edit\" href=\"https://example.org/edit/1\"/>" ++
  "<link href=\"https://example.org/1\"/><updated>2026-12-06T08:00:00Z</updated></entry>" ++
  "<entry><title>Second</title><link rel=\"alternate\" href=\"2\"/><published>2026-12-07T08:00:00Z</published></entry>" ++
  "</feed>"

#guard (parseText "https://www.w3.org/news/feed/" rssFixture).toOption ==
  some { title := "W3C News", items := [
    { title := "CSS news", link := "https://www.w3.org/news/b/", date := "2026-12-08" },
    { title := "Older & wiser", link := "https://www.w3.org/news/a/", date := "2026-12-05" },
    { title := "Script link", link := "", date := "" }] }
#guard (parseText "https://example.org/feed.atom" atomFixture).toOption ==
  some { title := "Example Atom", items := [
    { title := "Second", link := "https://example.org/2", date := "2026-12-07" },
    { title := "A <tag> title", link := "https://example.org/1", date := "2026-12-06" }] }
-- Malformed documents are refused with a reason, never read in part.
#guard match parseText "" "<rss version=\"2.0\"><channel><title>x</title>" with
  | .error e => e.startsWith "not a feed: XML error" | .ok _ => false
#guard (match parseText "" "<html><body>x</body></html>" with | .error e => e == "not a feed: neither RSS 2.0 nor Atom 1.0" | .ok _ => false)
#guard (match parseText "" "<feed><title>no namespace</title></feed>" with | .error e => e == "not a feed: neither RSS 2.0 nor Atom 1.0" | .ok _ => false)
#guard (match parseText "" "<rss version=\"2.0\"></rss>" with | .error e => e == "not a feed: an RSS document with no channel" | .ok _ => false)
#guard (parseText "" "<a:feed xmlns:a=\"http://www.w3.org/2005/Atom\"><a:title>P</a:title></a:feed>").toOption ==
  some { title := "P", items := [] }

/-! ## The list of feeds and the cache -/

/-- A feed URL that the list takes: `http` or `https`, at most `maxUrl` characters, serialised. -/
def feedUrl (typed : String) : Except String String :=
  let t := typed.trimAscii.toString
  if t.isEmpty then .error "a feed address is required" else
  if t.length > maxUrl then .error "a feed address is at most 2048 characters" else
  match WHATWG.URL.parseUrl t with
  | some u => if u.scheme == "http" || u.scheme == "https" then .ok u.href
      else .error "a feed address is http or https"
  | none => .error "a feed address must be an absolute URL"

#guard feedUrl " https://www.w3.org/news/feed/ " == .ok "https://www.w3.org/news/feed/"
#guard (feedUrl "file:///etc/passwd").isOk == false && (feedUrl "w3.org").isOk == false

/-- One feed of the cache: its name from the list or the document, the last good items, the
state of the last fetch (`ok` or the reason), and when it was checked and last fetched (ms). -/
structure Cached where
  url : String
  name : String := ""
  items : List Item := []
  state : String := ""
  checked : Nat := 0
  fetched : Nat := 0
  deriving BEq, Repr, Inhabited

private def jstr (j : Json) (k : String) : String := match j.field? k with | some (.string s) => s | _ => ""
private def jnat (j : Json) (k : String) : Nat := match j.field? k with | some (.number n) => n.toNat?.getD 0 | _ => 0
private def jarr (j : Json) (k : String) : List Json := match j.field? k with | some (.array xs) => xs | _ => []
private def num (n : Nat) : Json := .number (toString n)

def Item.json (i : Item) : Json :=
  .object ([("name", .string i.title)] ++ (if i.link.isEmpty then [] else [("url", .string i.link)]) ++
    (if i.date.isEmpty then [] else [("datePublished", .string i.date)]))

def Item.ofJson (j : Json) : Item := { title := jstr j "name", link := jstr j "url", date := jstr j "datePublished" }

def Cached.json (c : Cached) : Json :=
  .object [("url", .string c.url), ("name", .string c.name), ("state", .string c.state),
    ("checked", num c.checked), ("fetched", num c.fetched), ("items", .array (c.items.map Item.json))]

def Cached.ofJson (j : Json) : Cached :=
  { url := jstr j "url", name := jstr j "name", state := jstr j "state", checked := jnat j "checked",
    fetched := jnat j "fetched", items := ((jarr j "items").map Item.ofJson).take itemsShown }

/-- The feeds of a list resource (`WebState.feedsDoc`): URL and name, in order. -/
def listOf (doc : Json) : List (String × String) :=
  ((jarr doc "itemListElement").filterMap fun e =>
    let u := jstr e "url"
    if u.isEmpty then none else some (u, jstr e "name")).take maxFeeds

def cacheOf (doc : Json) : List Cached := ((jarr doc "feeds").map Cached.ofJson).filter (!·.url.isEmpty)

/-- The host part of a URL, as the name of a feed that has none yet. -/
def hostOf (url : String) : String := ((WHATWG.URL.parseUrl url).map (·.hostname)).getD url

def nameOf (feeds : List (String × String)) (cache : List Cached) (url : String) : String :=
  let listed := ((feeds.lookup url).getD "").trimAscii.toString
  if !listed.isEmpty then listed else
  match cache.find? (·.url == url) with
  | some c => if c.name.isEmpty then hostOf url else c.name
  | none => hostOf url

/-! ## When to fetch, and the cache after a fetch -/

/-- The feeds to fetch now: each one never checked, or checked `refreshAfter` ms ago or more. With
none, the ms until the next one is due (0: nothing to fetch). -/
def due (feeds : List (String × String)) (cache : List Cached) (now : Nat) : List String × Nat :=
  let checkedAt := fun (u : String) => ((cache.find? (·.url == u)).map (·.checked)).getD 0
  let urls := feeds.map (·.1)
  let ready := urls.filter fun u => checkedAt u == 0 || now ≥ checkedAt u + refreshAfter
  if !ready.isEmpty then (ready, 0) else
  match urls.map (fun u => checkedAt u + refreshAfter - now) with
  | [] => ([], 0)
  | w :: ws => ([], ws.foldl min w)

#guard due defaults [] 5 == (defaults.map (·.1), 0)
#guard due [("u", "")] [{ url := "u", checked := 10 }] 20 == ([], refreshAfter - 10)
#guard due [] [] 5 == ([], 0)

/-- One fetch result: the URL, and the feed or the reason it failed. -/
structure Result where
  url : String
  outcome : Except String Feed

def Result.json (r : Result) : Json :=
  match r.outcome with
  | .ok f => .object [("url", .string r.url), ("title", .string f.title), ("items", .array (f.items.map Item.json))]
  | .error e => .object [("url", .string r.url), ("error", .string e)]

def Result.ofJson (j : Json) : Result :=
  { url := jstr j "url",
    outcome := match j.field? "error" with
      | some (.string e) => .error e
      | _ => .ok { title := jstr j "title", items := ((jarr j "items").map Item.ofJson).take itemsShown } }

/-- The cache after a fetch at `now`: a feed that answered gets its items; a failed one keeps its
last good items with the reason; feeds no longer in the list leave the cache. -/
def settle (feeds : List (String × String)) (cache : List Cached) (results : List Result) (now : Nat) : List Cached :=
  feeds.map fun (url, _) =>
    let old := (cache.find? (·.url == url)).getD { url }
    match results.find? (·.url == url) with
    | none => old
    | some r => match r.outcome with
      | .ok f =>
        let name := if f.title.isEmpty then old.name else f.title
        { old with name, items := f.items, state := "ok", checked := now, fetched := now }
      | .error e => { old with state := e, checked := now }

#guard settle [("u", "")] [({ url := "u", items := [({ title := "kept" } : Item)], state := "ok" } : Cached)]
    [({ url := "u", outcome := .error "HTTP 404" } : Result)] 9 ==
  [({ url := "u", items := [({ title := "kept" } : Item)], state := "HTTP 404", checked := 9 } : Cached)]
#guard settle [] [{ url := "gone" }] [] 1 == []

/-! ## The new tab page section -/

/-- The state of a feed that the browser did not fetch because the host is in Tor mode
(`feedSync` with `tor: true`). The host's carrier of feeds and pod syncs has no Tor route, so a
fetch in Tor mode is not made: a direct fetch would show the person's IP address to the feed
server (https://github.com/danbri/factoidal-core/issues/1524). -/
def torRefused : String := "not fetched while Tor is on"

/-- The state line of a feed: "" when its last fetch was good. -/
def stateLine (name : String) (c : Cached) : String :=
  if c.state == "ok" then "" else
  if c.state.isEmpty then name ++ ": not loaded yet" else
  let reason := if c.state.startsWith "not a feed" || c.state == torRefused then c.state
    else "not reachable (" ++ c.state ++ ")"
  name ++ ": " ++ reason

#guard stateLine "W3C News" { url := "u", state := "HTTP 404" } == "W3C News: not reachable (HTTP 404)"
#guard stateLine "W3C News" { url := "u", state := torRefused } == "W3C News: not fetched while Tor is on"

def itemHtml (source : String) (i : Item) : String :=
  let title := if i.link.isEmpty then escape i.title
    else "<a href=\"" ++ escape i.link ++ "\">" ++ escape i.title ++ "</a>"
  "<li>" ++ title ++ " <span class=\"src\">" ++ escape source ++
    (if i.date.isEmpty then "" else ", " ++ escape i.date) ++ "</span></li>"

/-- The feeds section of the new tab page: per feed its name, its newest items and its state
line. -/
def sectionHtml (feeds : List (String × String)) (cache : List Cached) : String :=
  let body := String.join (feeds.map fun (url, _) =>
    let name := nameOf feeds cache url
    let c := (cache.find? (·.url == url)).getD { url }
    let items := c.items.take itemsShown
    let line := stateLine name c
    "<h3>" ++ escape name ++ "</h3>" ++
      (if items.isEmpty then "" else "<ul class=\"feed\">" ++ String.join (items.map (itemHtml name)) ++ "</ul>") ++
      (if line.isEmpty then "" else "<p class=\"state\">" ++ escape line ++ "</p>"))
  let empty := if feeds.isEmpty then "<p class=\"note\">No feeds. Add one in Settings.</p>" else ""
  "<div class=\"card\" id=\"feeds\"><h2>Feeds</h2>" ++ empty ++ body ++
    "<p class=\"note\">Change the list in <a href=\"foafnaut://settings\">Settings</a>.</p></div>"

/-- The marker of `pages/newtab.html` where the section goes. -/
def marker : String := "<!-- foafnaut:feeds -->"

/-- The new tab page with the feeds section. -/
def newTabSource (feeds : List (String × String)) (cache : List Cached) : String :=
  WebShell.desktopNewTabSource.replace marker (sectionHtml feeds cache)

#guard (WebShell.desktopNewTabSource.splitOn marker).length == 2
def sampleNewTab : String := newTabSource [("https://www.w3.org/news/feed/", "W3C News")]
  [({ url := "https://www.w3.org/news/feed/", state := "HTTP 404",
      items := [({ title := "A & B", link := "https://www.w3.org/a", date := "2026-12-08" } : Item)] } : Cached)]

#guard (sampleNewTab.splitOn "<a href=\"https://www.w3.org/a\">A &amp; B</a> <span class=\"src\">W3C News, 2026-12-08</span>").length == 2 &&
  (sampleNewTab.splitOn "W3C News: not reachable (HTTP 404)").length == 2 &&
  (sampleNewTab.splitOn "href=\"foafnaut://app/first\"><b>Foafnaut intro: animation with sound</b>").length == 2

/-- The showcase addresses that the new tab page links (`foafnaut://showcase/NAME`). -/
def showcaseLinks (source : String) : List String :=
  ((source.splitOn "href=\"foafnaut://showcase/").drop 1).map fun part => (part.splitOn "\"").head!

-- The Showcase card comes before the other cards, the intro is its first link, and every showcase
-- link of the new tab page names a page that the engine holds (issue 1562).
#guard (sampleNewTab.splitOn "<h2>Showcase</h2>").length == 2 &&
  ((sampleNewTab.splitOn "<h2>Showcase</h2>").head!.splitOn "<h2>").length == 1 &&
  (((sampleNewTab.splitOn "<h2>Showcase</h2>")[1]!.splitOn "href=\"")[1]!).startsWith "foafnaut://app/first\""
#guard (showcaseLinks sampleNewTab).length ≥ 8 && (showcaseLinks sampleNewTab).all WebShowcase.names.contains

/-! ## Settings -/

/-- The Feeds section of Settings: each feed with a Remove button, and a field to add one. The
forms are GET forms to `foafnaut://settings` (`settingsForm`), as the pod fields are. -/
def settingsHtml (feeds : List (String × String)) : String :=
  let rows := String.join (feeds.map fun (url, name) =>
    "<li>" ++ escape (if name.isEmpty then hostOf url else name) ++ " <code>" ++ escape url ++ "</code> " ++
      "<form action=\"foafnaut://settings\" method=\"get\"><input type=\"hidden\" name=\"unfeed\" value=\"" ++
      escape url ++ "\"><button type=\"submit\">Remove</button></form></li>")
  "<h2>Feeds</h2><p>The feeds of the new tab page. The list is a resource of the profile " ++
  "(<code>/foafnaut/feeds.jsonld</code>), kept in the bookmarks pod when one is set.</p>" ++
  (if feeds.isEmpty then "<p>No feeds.</p>" else "<ul>" ++ rows ++ "</ul>") ++
  "<form action=\"foafnaut://settings\" method=\"get\"><label for=\"feed\">Feed address (RSS 2.0 or Atom)</label> " ++
  "<input id=\"feed\" type=\"url\" name=\"feed\" value=\"\"> <button type=\"submit\">Add feed</button></form>"

/-- Settings with the Feeds section, before the pod section when there is one, else at the end of
the body. -/
def withSettings (html : String) (feeds : List (String × String)) : String :=
  let part := settingsHtml feeds
  if (html.splitOn "<h2>Bookmarks pod</h2>").length > 1 then
    html.replace "<h2>Bookmarks pod</h2>" (part ++ "<h2>Bookmarks pod</h2>")
  else if (html.splitOn "</body>").length > 1 then html.replace "</body>" (part ++ "</body>")
  else html ++ part

/-- A Feeds form of Settings: `feed=URL` adds, `unfeed=URL` removes. Only an activated, same-tab
GET from the committed Settings document gives one, as `WebRoute.storageRootForm`. -/
def settingsForm (site : WebRoute.Site) (document base url method target : String) (activated : Bool) :
    Option (String × String) := do
  if document != WebRoute.pageURL site "settings" || !activated || method != "get" || !target.isEmpty then
    none
  else
    let .ok (.foafnaut rest) := WebRoute.analyze base url | none
    let [path, field] := (String.ofList rest).splitOn "?" | none
    if path != "settings" || field.contains '&' || field.contains '#' || field.utf8ByteSize > 16384 then none
    else if field.startsWith "feed=" then some ("feedAdd", WebRoute.decodeQuery (field.drop 5).toString)
    else if field.startsWith "unfeed=" then some ("feedRemove", WebRoute.decodeQuery (field.drop 7).toString)
    else none

/-- Kind: authority. Says: a page other than Settings cannot change the list of feeds through a
form. Does not say: which feeds are safe to read. -/
theorem settingsForm_untrusted (site : WebRoute.Site) (document base url method target : String)
    (h : document ≠ WebRoute.pageURL site "settings") (activated : Bool) :
    settingsForm site document base url method target activated = none := by
  simp [settingsForm, h]

#print axioms settingsForm_untrusted

#guard settingsForm {} "foafnaut://settings" "" "foafnaut://settings?feed=https%3A%2F%2Fa.test%2Frss" "get" "" true ==
  some ("feedAdd", "https://a.test/rss")
#guard settingsForm {} "foafnaut://settings" "" "foafnaut://settings?unfeed=https%3A%2F%2Fa.test%2Frss" "get" "" true ==
  some ("feedRemove", "https://a.test/rss")
#guard (settingsForm {} "https://evil.test/" "" "foafnaut://settings?feed=x" "get" "" true).isNone
#guard (settingsForm {} "foafnaut://settings" "" "foafnaut://settings?pod=x" "get" "" true).isNone

/-! ## The fetch: one top-level GET of `Net.Navigation` for each feed

The sync state between steps (JSON): `feeds` (URLs to fetch), `done` (results so far), `hops`
(the answer heads of the feed in progress, without bodies). Each step starts the feed's
navigation again and gives it the recorded answers (`replay`): the same steps, so the same
wire. -/

open L4Factoidal.Net in
/-- One wire of the browser's network code as JSON (the form of `WebScripts.wireJson`). -/
def wireJson (w : PageFetch.Wire) : Json :=
  .object ([("id", num w.id), ("method", .string w.method), ("url", .string w.url),
      ("headers", .array (w.headers.map fun (n, v) => .array [.string n, .string v]))] ++
      (match w.body with | some b => [("bodyBase64", .string (WHATWG.Base64.encode b))] | none => []) ++
      (if w.resolve then [("resolve", .bool true)] else []) ++
      (if w.address.isEmpty then [] else [("address", .string w.address), ("port", num w.port)]) ++
      (if w.tor then [("tor", .bool true), ("partition", .string w.partition)] else []))

open L4Factoidal.Net in
/-- The host's answer to a wire (`{addresses}` for a lookup, `{status, statusText, headers,
bodyBase64}` for an exchange, `error` for a failed one), with or without its body. -/
def answerOf (x : Json) (withBody : Bool) : PageFetch.Answer :=
  let hs : List (String × String) := (jarr x "headers").filterMap fun
    | .array [.string n, .string v] => some (n, v)
    | _ => none
  let body := if !withBody then ByteArray.empty else
    match x.field? "bodyBase64" with
    | some (.string b) => (WHATWG.Base64.decode b).getD ByteArray.empty
    | _ => ByteArray.empty
  { status := jnat x "status", statusText := jstr x "statusText", headers := hs, body, url := jstr x "url",
    addresses := (jarr x "addresses").filterMap fun | .string a => some a | _ => none }

/-- An answer head as kept in the sync state: no body. -/
def headJson (x : Json) : Json :=
  .object ((match x with | .object fs => fs | _ => []).filter (·.1 != "bodyBase64"))

open L4Factoidal.Net in
/-- The navigation of `url` after the recorded answers `hops`. -/
def replay (url : String) (hops : List Json) : Navigation.Table × Navigation.Out :=
  let start := Navigation.start {} url "GET" "" .default none "" false
  hops.foldl (fun (tab, o) h => match o with
    | .wire id _ => Navigation.answer tab id (answerOf h false)
    | _ => (tab, o)) start

/-- What a step gives the host: the next wire with the state, or the results. -/
def stepAnswer (feeds : List String) (results : List Json) (hops : List Json) : Json :=
  let rec go : Nat → List String → List Json → List Json → Json
    | 0, _, rs, _ => .object [("done", .object [("results", .array rs)])]
    | _, [], rs, _ => .object [("done", .object [("results", .array rs)])]
    | f + 1, url :: rest, rs, hs =>
      if hs.length > maxHops then go f rest (rs ++ [(Result.json { url, outcome := .error "too many steps" })]) []
      else match (replay url hs).2 with
        | .wire _ w => .object [("sync", .object [("feeds", .array ((url :: rest).map .string)),
            ("results", .array rs), ("hops", .array hs)]), ("wire", wireJson w)]
        | .fail _ why => go f rest (rs ++ [Result.json { url, outcome := .error why }]) []
        | .done .. => go f rest (rs ++ [Result.json { url, outcome := .error "no response" }]) []
  go (feeds.length + 1) feeds results hops

/-- The reason of a response that is not a feed: `HTTP 404`, else the status. -/
def statusReason (status : Nat) : String := s!"HTTP {status}"

open L4Factoidal.Net in
/-- `feedSync` with the host in direct mode: `begin` with `feeds` (URLs); `reply` with `sync`
(the state of the last answer) and `reply` (the host's answer to its wire). Answers
`{sync, wire}` or `{done:{results}}`. -/
def syncDirect (request : Json) : Json :=
  let action := jstr request "action"
  if action == "begin" then
    let feeds := ((jarr request "feeds").filterMap fun | .string u => some u | _ => none).take maxFeeds
    stepAnswer feeds [] []
  else if action == "reply" then
    let s := (request.field? "sync").getD (.object [])
    let feeds := (jarr s "feeds").filterMap fun | .string u => some u | _ => none
    let results := jarr s "results"
    let hops := jarr s "hops"
    let reply := (request.field? "reply").getD (.object [])
    match feeds with
    | [] => .object [("done", .object [("results", .array results)])]
    | url :: rest =>
      let (tab, o) := replay url hops
      match o with
      | .wire id _ =>
        let hostError := (jstr reply "error").take 80 |>.toString
        match (Navigation.answer tab id (answerOf reply true)).2 with
        | .wire .. => stepAnswer (url :: rest) results (hops ++ [headJson reply])
        | .fail _ why =>
          let why := if why == "network error" && !hostError.isEmpty then why ++ ": " ++ hostError else why
          stepAnswer rest (results ++ [Result.json { url, outcome := .error why }]) []
        | .done _ status _ final _ =>
          let outcome := if 200 ≤ status && status < 300 then parse final (answerOf reply true).body
            else .error (statusReason status)
          stepAnswer rest (results ++ [Result.json { url, outcome }]) []
      | _ => stepAnswer rest (results ++ [Result.json { url, outcome := .error "no request" }]) []
  else .object [("error", .string "feedSync: unknown action")]

/-- The host is in Tor mode: `tor: true` in the `feedSync` request. The host sends it on `begin`
and on each `reply`. -/
def torOn (request : Json) : Bool := request.field? "tor" == some (.bool true)

/-- `feedSync` in Tor mode: no wire. Each feed of the request that has no result yet gets the
state `torRefused`; the results of earlier steps stay. -/
def torAnswer (request : Json) : Json :=
  let urls := fun (j : Json) => (jarr j "feeds").filterMap fun | .string u => some u | _ => none
  let s := (request.field? "sync").getD (.object [])
  let (feeds, earlier) := if jstr request "action" == "begin" then ((urls request).take maxFeeds, [])
    else (urls s, jarr s "results")
  .object [("done", .object [("results", .array
    (earlier ++ feeds.map fun url => Result.json { url, outcome := .error torRefused }))])]

/-- Op `feedSync`. In Tor mode (`torOn`) the answer is `torAnswer`; else `syncDirect`. -/
def syncOp (request : Json) : Json :=
  if torOn request then torAnswer request else syncDirect request

/-- Kind: privacy invariant. Says: while the host is in Tor mode (`tor: true` in the request),
every answer of `feedSync` is a `done` result, so it names no wire: no lookup and no connection
is made for a feed. Does not say: that the host sends `tor: true` when its Tor setting is on (the
host is tested: `native-core` `feeds` tests), or anything about requests other than feeds. -/
theorem syncOp_tor_no_wire (request : Json) (h : torOn request = true) :
    ∃ results, syncOp request = .object [("done", .object [("results", .array results)])] := by
  simp only [syncOp, h, if_true, torAnswer]
  exact ⟨_, rfl⟩

#print axioms syncOp_tor_no_wire

-- Tor mode, begin: no wire; each feed is refused with the state `torRefused`.
#guard
  let a := syncOp (.object [("action", .string "begin"), ("tor", .bool true),
    ("feeds", .array [.string "https://www.w3.org/news/feed/", .string "https://b.test/rss"])])
  a.field? "wire" == none &&
  (match a.field? "done" with
   | some done => (jarr done "results").map (fun r => ((Result.ofJson r).url,
       match (Result.ofJson r).outcome with | .error e => e | .ok _ => "")) ==
       [("https://www.w3.org/news/feed/", torRefused), ("https://b.test/rss", torRefused)]
   | none => false)
-- Tor turned on during a fetch: the reply makes no further wire; the earlier result stays.
#guard
  let a := syncOp (.object [("action", .string "begin"), ("feeds", .array [.string "https://a.test/rss"])])
  let b := syncOp (.object [("action", .string "reply"), ("tor", .bool true), ("sync", (a.field? "sync").getD .null),
    ("reply", .object [("id", num 1), ("addresses", .array [.string "93.184.215.14"])])])
  (a.field? "wire").isSome && b.field? "wire" == none &&
  (match b.field? "done" with
   | some done => (jarr done "results").length == 1
   | none => false)
-- `tor: false` is direct mode.
#guard
  let a := syncOp (.object [("action", .string "begin"), ("tor", .bool false), ("feeds", .array [.string "https://a.test/rss"])])
  (a.field? "wire").isSome

-- A lookup, then a 301 to another host, then its lookup and a 200 with an RSS body: the results
-- have the feed, and the second request went to the redirected URL.
#guard
  let a := syncOp (.object [("action", .string "begin"), ("feeds", .array [.string "https://a.test/rss"])])
  let step := fun (prev : Json) (reply : Json) =>
    syncOp (.object [("action", .string "reply"), ("sync", (prev.field? "sync").getD .null), ("reply", reply)])
  let b := step a (.object [("id", num 1), ("addresses", .array [.string "93.184.215.14"])])
  let c := step b (.object [("id", num 1), ("status", num 301), ("headers", .array [.array [.string "Location", .string "https://b.test/feed"]])])
  let d := step c (.object [("id", num 1), ("addresses", .array [.string "93.184.215.15"])])
  let e := step d (.object [("id", num 1), ("status", num 200),
    ("headers", .array [.array [.string "Content-Type", .string "application/rss+xml"]]),
    ("bodyBase64", .string (WHATWG.Base64.encode rssFixture.toUTF8))])
  (a.field? "wire" >>= (·.field? "resolve")) == some (.bool true) &&
  (d.field? "wire" >>= (·.field? "url")) == some (.string "https://b.test/feed") &&
  (match e.field? "done" with
   | some done => (match jarr done "results" with
      | [r] => (Result.ofJson r).url == "https://a.test/rss" && ((Result.ofJson r).outcome.toOption.map (·.items.length)) == some 3
      | _ => false)
   | none => false)
-- A 404, and a name that resolves to a special-purpose address, are failures with their reason.
#guard
  let a := syncOp (.object [("action", .string "begin"), ("feeds", .array [.string "https://a.test/rss", .string "https://c.test/x"])])
  let step := fun (prev : Json) (reply : Json) =>
    syncOp (.object [("action", .string "reply"), ("sync", (prev.field? "sync").getD .null), ("reply", reply)])
  let b := step a (.object [("id", num 1), ("addresses", .array [.string "93.184.215.14"])])
  let c := step b (.object [("id", num 1), ("status", num 404)])
  let c := step c (.object [("id", num 1), ("addresses", .array [.string "10.0.0.1"])])
  match c.field? "done" with
  | some done => ((jarr done "results").map fun r => ((Result.ofJson r).outcome.toOption.isNone,
      match (Result.ofJson r).outcome with | .error e => e | .ok _ => "")) ==
      [(true, "HTTP 404"), (true, "refused: the name resolves to a special-purpose address")]
  | none => false

end WebFeeds

