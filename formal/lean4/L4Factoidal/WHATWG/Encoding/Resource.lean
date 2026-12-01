import L4Factoidal.WHATWG.Encoding.Core
import L4Factoidal.WHATWG.MimeType

/-!
# Character decoding for classic scripts and stylesheets

The transport delivers the Content-Type field and bytes. The document supplies
the environment encoding. CSS Syntax §3.2 adds the initial ASCII declaration
for sheets. Classic scripts follow HTML's classic-script fetch steps. Both use
the Encoding Standard decoder, which gives the byte order mark precedence.
-/

namespace L4Factoidal.WHATWG.Encoding.Resource
open L4Factoidal.WHATWG

inductive Kind where
  | style
  | classicScript
  deriving BEq

def transport (contentType : String) : Option Encoding :=
  (MimeType.extract contentType).bind (fun mime => (mime.param "charset").bind getEncoding)

/-- CSS Syntax §3.2 examines the exact initial ASCII byte prefix and a complete
declaration within the first 1024 bytes. -/
def cssDeclaration (bytes : ByteArray) : Option Encoding := do
  let marker := "@charset \"".toUTF8.data.toList
  let header := (bytes.extract 0 1024).data.toList
  if header.take marker.length != marker then return ← none
  let tail := header.drop marker.length
  let label := tail.takeWhile (· != 0x22)
  if !label.all (· ≤ 0x7F) then return ← none
  match tail.drop label.length with
  | 0x22 :: 0x3B :: _ =>
    let name ← String.fromUTF8? (ByteArray.mk label.toArray)
    match ← getEncoding name with
    | .utf_16be | .utf_16le => pure .utf_8
    | e => pure e
  | _ => none

def fallback (kind : Kind) (bytes : ByteArray) (contentType environment : String) : Encoding :=
  ((transport contentType).orElse (fun _ =>
    match kind with
    | .style => cssDeclaration bytes
    | .classicScript => none)).orElse (fun _ => getEncoding environment) |>.getD .utf_8

/-- Kind: encoding selection.
Says: a recognised transport label supplies the fallback before a declaration or environment.
Does not say: a fallback takes precedence over a byte order mark. -/
theorem fallback_of_transport (kind : Kind) (bytes : ByteArray) (contentType environment : String)
    (encoding : Encoding) (h : transport contentType = some encoding) :
    fallback kind bytes contentType environment = encoding := by
  simp [fallback, h]

/-- The selected encoding and decoded text. Valid UTF-8 without a BOM takes
the same byte-preserving conversion already used by the document decoder. -/
def decode (kind : Kind) (bytes : ByteArray) (contentType environment : String) : Encoding × String :=
  match bomSniff bytes with
  | some encoding => (encoding, Encoding.decode bytes encoding)
  | none =>
    let encoding := fallback kind bytes contentType environment
    if encoding == .utf_8 then
      match String.fromUTF8? bytes with
      | some text => (encoding, text)
      | none => (encoding, Encoding.decode bytes encoding)
    else (encoding, Encoding.decode bytes encoding)

/-- Kind: encoding selection.
Says: the encoding reported for bytes with a BOM is the encoding detected from that BOM.
Does not say: how a higher-level parser uses the resulting text. -/
theorem decode_encoding_of_bom (kind : Kind) (bytes : ByteArray) (contentType environment : String)
    (encoding : Encoding) (h : bomSniff bytes = some encoding) :
    (decode kind bytes contentType environment).1 = encoding := by
  simp [decode, h]

#print axioms fallback_of_transport
#print axioms decode_encoding_of_bom

#guard cssDeclaration "@charset \"utf-16le\";p{}".toUTF8 == some .utf_8
#guard cssDeclaration "@charset  \"windows-1252\";".toUTF8 == none
#guard cssDeclaration "@charset 'windows-1252';".toUTF8 == none
#guard cssDeclaration ("@charset \"".toUTF8 ++
  (String.ofList (List.replicate 1024 ' ')).toUTF8 ++ "windows-1252\";".toUTF8) == none
#guard (decode .style ⟨#[0xE9]⟩ "text/css; charset=windows-1252" "UTF-8").2 == "é"
#guard (decode .classicScript ⟨#[0xE9]⟩ "text/javascript" "windows-1252").2 == "é"
#guard (decode .classicScript ("@charset \"windows-1252\";".toUTF8 ++ ⟨#[0xE9]⟩) "" "").1 == .utf_8
#guard (decode .style ⟨#[0xFF, 0xFE, 0xE9, 0]⟩ "text/css; charset=UTF-8" "").2 == "é"
#guard (decode .style ⟨#[0xEF, 0xBB, 0xBF, 0x61, 0]⟩ "" "").2 == "a\x00"

end L4Factoidal.WHATWG.Encoding.Resource
