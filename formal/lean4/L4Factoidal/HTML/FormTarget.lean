/-
Copyright (c) 2026 Dan Brickley. All rights reserved.
-/
import L4Factoidal.Net.PageFetch
import L4Factoidal.Net.ReferrerPolicy

/-!
# The navigable that a form submission opens (WHATWG HTML §4.10.21.3, §7.3.1.7)

A form whose target is `_blank` (its `target`, a submitter's `formtarget`, or the document's
`base` element's `target`) navigates a new navigable. Two values of that navigable come from
the form's link types (its `rel` attribute, §4.6.6):

* the opener: §4.6.4 "get an element's noopener" (`noopener`). With noopener the new
  navigable is a top-level traversable with no opener; else it is an auxiliary navigable whose
  opener is the form's window (§7.3.1.7 "the rules for choosing a navigable", step 8);
* the referrer: §4.10.21.3 "If the form element's link types include the noreferrer keyword,
  then set referrerPolicy to `no-referrer`"; else the policy of the form's document. The new
  document's `document.referrer` is the request's referrer (§3.1.3), which is
  `Net.PageFetch.referrerOf`.

The host gets these decisions; it does not make them.
-/

namespace L4Factoidal.HTML.FormTarget

/-- ASCII whitespace (Infra §4.6): TAB, LF, FF, CR, SPACE. -/
def asciiSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\x0C' || c == '\r'

/-- ASCII lowercase of a string (Infra §4.6). -/
def lowerAscii (s : String) : String := s.map fun c => if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- The link types of a `rel` value (§4.6.1): split on ASCII whitespace, ASCII lowercase. -/
def linkTypes (rel : String) : List String :=
  ((rel.splitToList asciiSpace).map lowerAscii).filter (!·.isEmpty)

/-- §4.6.4 "get an element's noopener", for a form (§4.10.21.3): true when the link types
include `noopener` or `noreferrer`, or when they do not include `opener` and the target is
`_blank` (ASCII case-insensitive). -/
def noopener (rel target : String) : Bool :=
  let ts := linkTypes rel
  ts.contains "noopener" || ts.contains "noreferrer" ||
    (!ts.contains "opener" && lowerAscii target == "_blank")

/-- §4.10.21.3: the link types include `noreferrer`, so the request's referrer policy is
`no-referrer`. -/
def noreferrer (rel : String) : Bool := (linkTypes rel).contains "noreferrer"

/-- The referrer of the navigation request of a form with link types `rel`, in the document of
URL `source` whose referrer policy token is `policyToken` ("" for none: the default policy
`strict-origin-when-cross-origin`, Referrer Policy §3), to `action`. "" is no referrer. -/
def referrer (rel source policyToken action : String) : String :=
  if noreferrer rel then "" else
  let policy := (Net.ReferrerPolicy.Policy.ofToken policyToken).getD .strictOriginWhenCrossOrigin
  match WHATWG.URL.parseUrl action with
  | some target => Net.PageFetch.referrerOf policy source target
  | none => ""

/-- Kind: conformance (§4.10.21.3). Says: a form with `noreferrer` sends no referrer, whatever
the document's policy. Does not say: anything of the policy of the response. -/
theorem referrer_noreferrer (rel source tok action : String) (h : noreferrer rel = true) :
    referrer rel source tok action = "" := by
  simp [referrer, h]

/-- Kind: conformance (§4.6.4). Says: `noreferrer` implies no opener. -/
theorem noopener_of_noreferrer (rel target : String) (h : noreferrer rel = true) :
    noopener rel target = true := by
  simp [noreferrer] at h
  simp [noopener, h]

-- The cases of WPT html/semantics/forms/form-submission-target/resources/reltester.js
#guard noopener "" "_blank"
#guard !noopener "opener" "_blank"
#guard noopener "noopener" "_blank"
#guard noopener "noreferrer" "_blank"
#guard noopener "noopener noreferrer" "_blank"
#guard noopener "noreferrer opener" "_blank"
#guard noopener "opener noopener" "_blank"
#guard noopener " OPENER\tNoOpener " "_BLANK"
#guard !noopener "" "frame"
#guard noopener "noopener" "frame"
#guard !noreferrer "noopener opener"
#guard noreferrer "noreferrer opener"
#guard linkTypes "  a\tB\nc  " == ["a", "b", "c"]
#guard referrer "" "http://web-platform.test:8000/a/b.html?x#f" "" "http://web-platform.test:8000/a/e.html" ==
  "http://web-platform.test:8000/a/b.html?x"
#guard referrer "noreferrer" "http://web-platform.test:8000/a/b.html" "" "http://web-platform.test:8000/a/e.html" == ""
#guard referrer "" "http://web-platform.test:8000/a/b.html" "" "http://www1.web-platform.test:8000/e.html" ==
  "http://web-platform.test:8000/"
#guard referrer "" "http://web-platform.test:8000/a/b.html" "no-referrer" "http://web-platform.test:8000/e.html" == ""

end L4Factoidal.HTML.FormTarget
