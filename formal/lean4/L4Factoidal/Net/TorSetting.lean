/-
L4Factoidal.Net.TorSetting — the confirmation text of the Tor switch in Foafnaut's Settings
(https://github.com/danbri/factoidal-core/issues/1060).

A Settings control must keep Tor off until the person types the exact confirmation in
the text field. It gives the text to `accepts` and uses the answer. The separate
transport review still determines whether such a control can be offered.
-/

namespace L4Factoidal.Net.TorSetting

/-- The text a person types to turn Tor mode on. -/
def confirmText : String := "this is not an anonymity-preserving Tor browser"

/-- The text field meets the confirmation condition for turning Tor mode on. -/
def accepts (s : String) : Bool := s == confirmText

/-- Kind: security theorem (the Settings confirmation). Says: `accepts` is true of exactly one
text, `confirmText`; every other text (another case, an added space, a missing hyphen, the empty
field) leaves Tor mode off. Does not say: that Tor mode is safe to use, or that the host asks for
the text before it turns Tor on (the host is tested, not proved). -/
theorem accepts_iff (s : String) : accepts s = true ↔ s = confirmText := by
  simp [accepts]

#print axioms accepts_iff

/-- Add the process-isolation notice to the desktop Settings template. -/
def withIsolationNote (source : String) : String :=
  source.replace "<!--foafnaut:tor-note-->"
    ("<h2>Tor</h2><p class=\"k\"><strong>Process isolation note</strong><br>" ++
      "When enabled, Tor runs in a worker inside the browser’s host process. " ++
      "Separate process isolation from page JavaScript and page WebAssembly is planned. " ++
      "Foafnaut’s Tor support provides limited privacy assurances and is suitable only " ++
      "where strong anonymity or privacy is unnecessary.</p>")

#guard accepts "this is not an anonymity-preserving Tor browser"
#guard !accepts "This is not an anonymity-preserving Tor browser"
#guard !accepts "this is not an anonymity-preserving tor browser"
#guard !accepts "this is not an anonymity-preserving Tor browser "
#guard !accepts " this is not an anonymity-preserving Tor browser"
#guard !accepts "this is not an anonymity-preserving Tor browser\n"
#guard !accepts "this is not an anonymity preserving Tor browser"
#guard !accepts "LOL-YOLO-I-WILL-REGRET-THIS-FOLLY"
#guard !accepts ""
#guard withIsolationNote "<h2>Sound</h2><!--foafnaut:tor-note--><h2>Look</h2>" ==
  ("<h2>Sound</h2><h2>Tor</h2><p class=\"k\"><strong>Process isolation note</strong><br>" ++
    "When enabled, Tor runs in a worker inside the browser’s host process. " ++
    "Separate process isolation from page JavaScript and page WebAssembly is planned. " ++
    "Foafnaut’s Tor support provides limited privacy assurances and is suitable only " ++
    "where strong anonymity or privacy is unnecessary.</p><h2>Look</h2>")

end L4Factoidal.Net.TorSetting
