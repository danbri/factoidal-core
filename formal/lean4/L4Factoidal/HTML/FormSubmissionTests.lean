/-
L4Factoidal.HTML.FormSubmissionTests — build-time checks (`#guard`) of
`HTML.FormSubmission`: the fast path (`WHATWG.URL.percentEncodeAfterEncoding`, one
encode-or-fail run per unencodable code point) agrees with the spec-level composition
(`componentSpec`: the encoder in mode html, then `encodeByte` per byte) for every
encoding that has an encoder, on encodable and unencodable code points; and the plan of a
GET form as the WPT `encoding/*-encode-form*` pages make it.
-/
import L4Factoidal.HTML.FormSubmission
import L4Factoidal.DOM.FormControls
import L4Factoidal.DOM.OfHtml

namespace L4Factoidal.HTML.FormSubmissionTests
open L4Factoidal.HTML.FormSubmission
open L4Factoidal.WHATWG.Encoding (Encoding getEncoding)

/-- Inputs with ASCII, the separators, a space, a `+`, CJK, Hangul, a symbol, a code point
above the BMP and U+FFFD: most are unencodable in some legacy encoding. -/
def samples : List String :=
  ["a b+c&d=e", "¥‾−", "一二,三", "가힣", "€é",
   "𠀀x", "�", "　", "｡ﾟ", ""]

-- The fast path is the specification's composition, in every encoding with an encoder.
#guard Encoding.all.all fun e =>
  (L4Factoidal.WHATWG.Encoding.getEncoder e).isNone || samples.all fun s => component e s == componentSpec e s

-- An unencodable code point is its numeric character reference, percent-encoded.
#guard component .shift_jis "가" == "%26%2344032%3B"
#guard component .euc_kr "丂" == "%EA%B2%95" || component .euc_kr "丂" == "%26%2319970%3B"
#guard component .iso_2022_jp "一가" == "%1B%24B0l%1B%28B%26%2344032%3B"
#guard component .utf_8 "a b" == "a+b"

-- Selecting the form's encoding (HTML §4.10.21.5).
#guard pickEncoding (some "  bogus euc-jp ") .utf_8 == .euc_jp
#guard pickEncoding (some "bogus") .shift_jis == .utf_8
#guard pickEncoding none .big5 == .big5
#guard pickEncoding (some "utf-16le") .utf_8 == .utf_8

-- Converting to name-value pairs (§4.10.21.6).
#guard normalizeLineBreaks "a\rb\nc\r\nd" == "a\r\nb\r\nc\r\nd"

/-- A form as `encoding/resources/encode-form-common.js` makes it. -/
def page : L4Factoidal.DOM.Dom := L4Factoidal.DOM.parseHtmlDocument
  "<!doctype html><meta charset=euc-jp><iframe name=frame-0></iframe>\
   <form method=GET action=/common/blank.html accept-charset=euc-jp target=frame-0>\
   <input name=input-0 value=\"一,二가\"></form>"

def formIn (d : L4Factoidal.DOM.Dom) : Nat := ((d.treeOrder 0).find? fun k => L4Factoidal.DOM.Forms.isHtml d k ["form"]).getD 0
def formNode : Nat := formIn page
def planOf (src url : String) : Option Plan :=
  let d := L4Factoidal.DOM.parseHtmlDocument src
  plan d (formIn d) none url .utf_8

#guard plan page formNode none "http://web-platform.test/encoding/x.html" .utf_8 ==
  some { target := "frame-0",
         url := "http://web-platform.test/common/blank.html?input-0=%B0%EC%2C%C6%F3%26%2344032%3B" }

-- POST (urlencoded, to http or https) is the action URL with the entries as its body; a
-- missing action is the document's URL. POST as multipart or to a file: URL is not planned.
#guard planOf "<form method=post><input name=a value='b c'></form>" "http://x.test/p" ==
  some { target := "", url := "http://x.test/p", method := "post", body := "a=b+c",
         contentType := "application/x-www-form-urlencoded" }
#guard planOf "<form method=post enctype=text/plain><input name=a value='b c'></form>" "http://x.test/p" ==
  some { target := "", url := "http://x.test/p", method := "post", body := "a=b c\r\n", contentType := "text/plain" }
#guard (planOf "<form method=post enctype=multipart/form-data><input name=a value=b></form>" "http://x.test/p").map (·.contentType) ==
  some "multipart/form-data; boundary=----FoafnautFormBoundary0x"
-- A GET sends the urlencoded entry list whatever the encoding type.
#guard (planOf "<form enctype=text/plain><input name=a value='b c'></form>" "http://x.test/p").map (·.url) ==
  some "http://x.test/p?a=b+c"
-- The entry list that the page script made (after the formdata event) replaces the form's own.
#guard (let d := L4Factoidal.DOM.parseHtmlDocument "<form method=post><input name=a value=b></form>"
  (plan d (formIn d) none "http://x.test/p" .utf_8 "" [] (some [("x", .str "y")])).map (·.body)) == some "x=y"
#guard planOf "<form method=post><input name=a value=b></form>" "file:///p.html" == none
#guard (planOf "<form method=get><button formmethod=post name=s value=v></button></form>" "http://x.test/p").map (·.method) == some "get"
#guard (planOf "<form><input name=a value='b c'><input type=checkbox name=k>\
  <input type=checkbox name=c checked><input name=d disabled value=x><button name=s value=v></button></form>"
  "http://x.test/p?q#f").map (·.url) == some "http://x.test/p?a=b+c&c=on#f"
#guard (planOf "<form action='javascript:x'><input name=a></form>" "http://x.test/") == none
-- A scheme of the user agent's own pages: GET only when the agent names it, never POST.
#guard (planOf "<form action='foafnaut:sparql'><textarea name=q>ASK {}</textarea></form>" "file:///p.html") == none
#guard (let d := L4Factoidal.DOM.parseHtmlDocument "<form action='foafnaut:sparql'><textarea name=q>ASK {}</textarea></form>"
  (plan d (formIn d) none "file:///p.html" .utf_8 "" ["foafnaut"]).map (·.url)) == some "foafnaut:sparql?q=ASK+%7B%7D"
-- The canonical form of those pages, `foafnaut://NAME` (a URL with NAME as its host): the GET
-- query goes after the name, and the browser routes it (WebRoute).
#guard (let d := L4Factoidal.DOM.parseHtmlDocument "<form action='foafnaut://sparql'><textarea name=q>ASK {}</textarea></form>"
  (plan d (formIn d) none "file:///p.html" .utf_8 "" ["foafnaut"]).map (·.url)) == some "foafnaut://sparql?q=ASK+%7B%7D"
#guard (let d := L4Factoidal.DOM.parseHtmlDocument "<form action='foafnaut://settings'><input name=pod value='https://p.example/a b'></form>"
  (plan d (formIn d) none "foafnaut://settings" .utf_8 "" ["foafnaut"]).map (·.url)) == some "foafnaut://settings?pod=https%3A%2F%2Fp.example%2Fa+b"
#guard (let d := L4Factoidal.DOM.parseHtmlDocument "<form method=post action='foafnaut:sparql'><input name=q value=x></form>"
  plan d (formIn d) none "file:///p.html" .utf_8 "" ["foafnaut"]) == none

-- The three encoding types on the cases of WPT `html/semantics/forms/form-submission-0/`
-- (urlencoded2, text-plain and multipart-formdata .window.js).
def mp (enc : Encoding) (es : Entries) : String := (entityBody "multipart/form-data" enc es).1
def tp (enc : Encoding) (es : Entries) : String := (entityBody "text/plain" enc es).1
def ue (enc : Encoding) (es : Entries) : String := (entityBody "application/x-www-form-urlencoded" enc es).1
def B : String := "------FoafnautFormBoundary0x"
def emptyFile (n : String) (t : String := "") : EntryValue := .file n t ByteArray.empty

#guard mp .utf_8 [("basic", .str "test")] ==
  B ++ "\r\nContent-Disposition: form-data; name=\"basic\"\r\n\r\ntest\r\n" ++ B ++ "--\r\n"
#guard (entityBody "multipart/form-data" .utf_8 []).2 == "multipart/form-data; boundary=----FoafnautFormBoundary0x"
#guard mp .utf_8 [("basic", emptyFile "file-test.txt" "text/plain")] ==
  B ++ "\r\nContent-Disposition: form-data; name=\"basic\"; filename=\"file-test.txt\"\r\nContent-Type: text/plain\r\n\r\n\r\n" ++ B ++ "--\r\n"
-- names: line breaks normalized, then CR, LF and `"` escaped; filenames: only escaped
#guard mp .utf_8 [("a\n\rb", .str "c")] ==
  B ++ "\r\nContent-Disposition: form-data; name=\"a%0D%0A%0D%0Ab\"\r\n\r\nc\r\n" ++ B ++ "--\r\n"
#guard mp .utf_8 [("a", emptyFile "b\n\rc\"" "text/plain")] ==
  B ++ "\r\nContent-Disposition: form-data; name=\"a\"; filename=\"b%0A%0Dc%22\"\r\nContent-Type: text/plain\r\n\r\n\r\n" ++ B ++ "--\r\n"
#guard mp .utf_8 [("a", .str "b\n\rc")] ==
  B ++ "\r\nContent-Disposition: form-data; name=\"a\"\r\n\r\nb\r\n\r\nc\r\n" ++ B ++ "--\r\n"
-- non-ASCII: the bytes of the encoding; unencodable: numeric character references
#guard mp .utf_8 [("áb", .str "ç")] ==
  B ++ "\r\nContent-Disposition: form-data; name=\"\xC3\xA1b\"\r\n\r\n\xC3\xA7\r\n" ++ B ++ "--\r\n"
#guard mp .windows_1252 [("aəb", .str "c\uFFFDd")] ==
  B ++ "\r\nContent-Disposition: form-data; name=\"a&#601;b\"\r\n\r\nc&#65533;d\r\n" ++ B ++ "--\r\n"
#guard mp .windows_1252 [("á", emptyFile "💩" "text/plain")] ==
  B ++ "\r\nContent-Disposition: form-data; name=\"\xE1\"; filename=\"&#128169;\"\r\nContent-Type: text/plain\r\n\r\n\r\n" ++ B ++ "--\r\n"
-- a file's type with a line break cannot add a header line
#guard mp .utf_8 [("a", emptyFile "f" "text/plain\r\nX: y")] ==
  B ++ "\r\nContent-Disposition: form-data; name=\"a\"; filename=\"f\"\r\nContent-Type: application/octet-stream\r\n\r\n\r\n" ++ B ++ "--\r\n"
-- the boundary occurs in no part
#guard (multipartBody .utf_8 [("a", .str "------FoafnautFormBoundary0x")]).2 == "----FoafnautFormBoundary1x"
#guard (multipartBody .utf_8 [("----FoafnautFormBoundary0x----FoafnautFormBoundary1x", .str "")]).2 == "----FoafnautFormBoundary2x"

#guard tp .utf_8 [("basic", .str "test")] == "basic=test\r\n"
#guard tp .utf_8 [("basic", emptyFile "file-test.txt")] == "basic=file-test.txt\r\n"
#guard tp .utf_8 [("a\x00b", .str "c")] == "a\x00b=c\r\n"
#guard tp .utf_8 [("a\nb", .str "c"), ("a", .str "b\n\rc")] == "a\r\nb=c\r\na=b\r\n\r\nc\r\n"
#guard tp .utf_8 [("a", emptyFile "ə.txt")] == "a=\xC9\x99.txt\r\n"
#guard tp .windows_1252 [("aəb", .str "c\uFFFDd")] == "a&#601;b=c&#65533;d\r\n"
#guard tp .windows_1252 [("á", emptyFile "💩")] == "\xE1=&#128169;\r\n"

#guard ue .utf_8 [("basic", emptyFile "file-test.txt")] == "basic=file-test.txt"
#guard ue .utf_8 [("a\x00b", .str "c")] == "a%00b=c"
#guard ue .utf_8 [("a\n\rb", .str "c")] == "a%0D%0A%0D%0Ab=c"
#guard ue .utf_8 [("a", emptyFile "b\n\rc")] == "a=b%0D%0A%0D%0Ac"
#guard ue .utf_8 [("a'b", .str "b\"c")] == "a%27b=b%22c"
#guard ue .windows_1252 [("aəb", .str "c\uFFFDd")] == "a%26%23601%3Bb=c%26%2365533%3Bd"

-- the prelude's encoding of a script entry list
#guard decodeScriptEntries "" == []
#guard decodeScriptEntries "0\x01a\x07@b\x01c\x021\x01f\x01n.txt\x01text/plain\x01\xFF\x07G" ==
  [("a\x00b", .str "c"), ("f", .file "n.txt" "text/plain" (ByteArray.mk #[0xFF, 0x07]))]

-- Implicit submission (Enter in a field, HTML §4.10.21.2): the default button is clicked; a
-- form with no submit button is submitted when at most one field blocks it; a disabled default
-- button, two blocking fields with no button, a textarea or a field with no form do nothing.
def implicitIn (src : String) (nth : Nat) : Option L4Factoidal.DOM.FormControls.Implicit :=
  let d := L4Factoidal.DOM.parseHtmlDocument src
  let fields := (d.treeOrder 0).filter fun k => L4Factoidal.DOM.Forms.isHtml d k ["input", "textarea"]
  L4Factoidal.DOM.FormControls.implicitSubmission d (fields[nth]?.getD 0)
def isClick : Option L4Factoidal.DOM.FormControls.Implicit → Bool
  | some (.click _) => true
  | _ => false
def isSubmit : Option L4Factoidal.DOM.FormControls.Implicit → Bool
  | some (.submit _) => true
  | _ => false
#guard isClick (implicitIn "<form><input name=q><button>Go</button></form>" 0)
#guard isClick (implicitIn "<form><input name=q><input name=r><input type=submit></form>" 1)
#guard isSubmit (implicitIn "<form><input name=q><input type=checkbox name=c></form>" 0)
#guard implicitIn "<form><input name=q><input name=r></form>" 0 == none
#guard implicitIn "<form><input name=q><button disabled>Go</button></form>" 0 == none
#guard implicitIn "<form><input name=q><button type=button>B</button></form>" 0 |> isSubmit
#guard implicitIn "<form><textarea name=t></textarea><button>Go</button></form>" 0 == none
#guard implicitIn "<input name=q><button>Go</button>" 0 == none

end L4Factoidal.HTML.FormSubmissionTests
