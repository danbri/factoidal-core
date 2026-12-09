/-
L4Factoidal.HTML.Download: what a navigation does with a response that is a download
(issue https://github.com/danbri/factoidal-core/issues/1542, sandboxed downloads flag).

- A response is a download when its `Content-Disposition` header field has the disposition
  type "attachment" (RFC 6266 §4.2: the type is a token before the first ";", compared ASCII
  case-insensitively). HTML §7.4.2.2 ("navigate", the "response is a download" branch) hands
  such a response to "download response handling".
- HTML §7.4.2.2 step "If the navigable's active document's active sandboxing flag set has its
  sandboxed downloads browsing context flag set ... then do not download" (HTML §7.1.5, the
  flag is set by `sandbox` without `allow-downloads`): the download is refused, and the user
  agent reads no more of the body.
- Otherwise the user agent downloads the body; the navigable keeps its document.
-/
namespace L4Factoidal.HTML.Download

/-- What the host does with a navigation's response. -/
inductive Handling where
  /-- Not a download: the response is the navigable's new document. -/
  | document
  /-- A download: the host reads the whole body and keeps the navigable's document. -/
  | download
  /-- A download that the sandbox refuses: the host stops reading the body. -/
  | refuse
  deriving Repr, DecidableEq, Inhabited

def Handling.name : Handling → String
  | .document => "document"
  | .download => "download"
  | .refuse => "refuse"

private def lower (s : String) : String :=
  String.ofList (s.toList.map fun c => if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c)

/-- The disposition type of a `Content-Disposition` value is "attachment" (RFC 6266 §4.2). -/
def isAttachment (contentDisposition : String) : Bool :=
  lower ((contentDisposition.splitOn ";").headD "").trimAscii.toString == "attachment"

/-- Download response handling (module text): `sandboxedDownloads` is the navigable's
sandboxed downloads browsing context flag. -/
def handling (sandboxedDownloads : Bool) (contentDisposition : String) : Handling :=
  if !isAttachment contentDisposition then .document
  else if sandboxedDownloads then .refuse
  else .download

#guard isAttachment "attachment" && isAttachment "Attachment; filename=\"a.txt\"" && isAttachment " attachment "
#guard !isAttachment "inline" && !isAttachment "" && !isAttachment "attachments"
#guard handling true "attachment" == .refuse && handling false "attachment" == .download
#guard handling true "inline" == .document && handling true "" == .document

/-- Kind: correctness theorem. Says: a navigable with the sandboxed downloads flag never
downloads. Does not say: anything about `<a download>`, which is not a navigation. -/
theorem sandboxed_never_downloads (cd : String) : handling true cd ≠ .download := by
  unfold handling
  split <;> simp

end L4Factoidal.HTML.Download
