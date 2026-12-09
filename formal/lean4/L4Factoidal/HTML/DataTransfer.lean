/-
L4Factoidal.HTML.DataTransfer: the drag data store and the `DataTransfer`,
`DataTransferItemList` and `DataTransferItem` operations (HTML §6.11.2 to §6.11.4), for
`new DataTransfer()` and for the drag events of `Hosts.PageEvents` (issue
https://github.com/danbri/factoidal-core/issues/1532).

Every decision is here: the format names ("text" is "text/plain", "url" is
"text/uri-list", ASCII lowercase), the item list, what each mode of the store allows
(read/write, read-only, protected, disabled), `types`, `getData("url")`, the values of
`effectAllowed` and `dropEffect`, and the answer to Lean's drag code (`echo`). The prelude
keeps the state of a store as the text that `serve` gives back, and the `File` objects of file
items (a `File` holds its bytes in the script heap): an item names its file by a number that
the prelude gives (`fileId`). It decides nothing.

`serve` takes and gives JSON text: the request `{"store": S, "mode": M, "dropEffect": D, "op":
OP, "args": [..]}`, the answer `{"store": S', "dropEffect": D', "value": V}` or `{"error":
NAME}`. `S` is the store's state (`Store.toJson`); a request with no store starts an empty one.
-/
import L4Factoidal.JSON.Parser
import L4Factoidal.JSON.Serialize

namespace L4Factoidal.HTML.DataTransfer
open L4Factoidal.JSON

/-- The mode of a drag data store as a `DataTransfer` object sees it (HTML §6.11.2). -/
inductive Mode where
  | readWrite | readOnly | protectedMode | disabled
  deriving Repr, DecidableEq, Inhabited

def Mode.ofName : String → Mode
  | "rw" => .readWrite
  | "ro" => .readOnly
  | "p" => .protectedMode
  | _ => .disabled

/-- The data of the items can be read: read/write and read-only mode. -/
def Mode.readable : Mode → Bool
  | .readWrite | .readOnly => true
  | _ => false

/-- One item of the drag data store item list (HTML §6.11.2): its kind (text or file), its
type string, its data (text) or the prelude's number for its `File`; `id` names it for the
prelude's `DataTransferItem` objects. -/
structure Item where
  id : Nat
  file : Bool := false
  type : String
  data : String := ""
  fileId : Nat := 0
  deriving Repr, BEq, Inhabited

structure Store where
  items : List Item := []
  effectAllowed : String := "none"
  /-- The next item id. -/
  next : Nat := 1
  deriving Repr, BEq, Inhabited

/-- The values of `dropEffect` and of `effectAllowed` (HTML §6.11.3). -/
def dropEffects : List String := ["none", "copy", "link", "move"]
def effectsAllowed : List String :=
  ["none", "copy", "copyLink", "copyMove", "link", "linkMove", "move", "all", "uninitialized"]

def asciiLower (s : String) : String :=
  String.ofList (s.toList.map fun c => if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c)

/-- A format as `setData`, `getData` and `clearData` take it (HTML §6.11.3): ASCII lowercase;
"text" is "text/plain", "url" is "text/uri-list". -/
def normalize (format : String) : String :=
  let f := asciiLower format
  if f == "text" then "text/plain" else if f == "url" then "text/uri-list" else f

/-- The first URL of a "text/uri-list" (HTML §6.11.3 `getData` step for "url"; RFC 2483): the
first line that is not empty and does not start with "#". -/
def firstUrl (list : String) : String :=
  let lines := ((list.splitOn "\r\n").flatMap (·.splitOn "\n")).flatMap (·.splitOn "\r")
  (lines.find? fun l => !l.isEmpty && !l.startsWith "#").getD ""

def stringItem? (st : Store) (type : String) : Option Item :=
  st.items.find? fun i => !i.file && i.type == type

/-- `types` (HTML §6.11.3): the types of the text items in order, then "Files" when there is a
file item; empty in disabled mode. -/
def types (st : Store) (m : Mode) : List String :=
  if m == .disabled then [] else
  let t := (st.items.filter (!·.file)).map (·.type)
  if st.items.any (·.file) then t ++ ["Files"] else t

/-- `getData(format)` (HTML §6.11.3). -/
def getData (st : Store) (m : Mode) (format : String) : String :=
  if !m.readable then "" else
  let f := asciiLower format
  match stringItem? st (normalize f) with
  | none => ""
  | some i => if f == "url" then firstUrl i.data else i.data

/-- `setData(format, data)` (HTML §6.11.3): in read/write mode, the text item of that format is
replaced; it goes to the end of the list. -/
def setData (st : Store) (m : Mode) (format data : String) : Store :=
  if m != .readWrite then st else
  let f := normalize format
  { st with items := st.items.filter (fun i => i.file || i.type != f) ++ [{ id := st.next, type := f, data }],
            next := st.next + 1 }

/-- `clearData(format)` (HTML §6.11.3): in read/write mode, the text items (of that format). -/
def clearData (st : Store) (m : Mode) (format : Option String) : Store :=
  if m != .readWrite then st else
  match format with
  | none => { st with items := st.items.filter (·.file) }
  | some f => let f := normalize f; { st with items := st.items.filter fun i => i.file || i.type != f }

/-- What an operation can throw (WebIDL exception names). -/
inductive Err where
  | notSupported | invalidState
  deriving Repr, BEq

def Err.name : Err → String
  | .notSupported => "NotSupportedError"
  | .invalidState => "InvalidStateError"

/-- `items.add(data, type)` (HTML §6.11.4): in read/write mode; a second text item of one type
throws NotSupportedError. The answer is the new item's id, none outside read/write mode. -/
def addString (st : Store) (m : Mode) (data type : String) : Except Err (Store × Option Nat) :=
  if m != .readWrite then .ok (st, none) else
  let t := asciiLower type
  if (stringItem? st t).isSome then .error .notSupported else
  .ok ({ st with items := st.items ++ [{ id := st.next, type := t, data }], next := st.next + 1 }, some st.next)

/-- `items.add(file)` (HTML §6.11.4): a file item with the file's type. -/
def addFile (st : Store) (m : Mode) (fileId : Nat) (type : String) : Store × Option Nat :=
  if m != .readWrite then (st, none) else
  ({ st with items := st.items ++ [{ id := st.next, file := true, type := asciiLower type, fileId }], next := st.next + 1 },
   some st.next)

/-- `items.remove(index)` (HTML §6.11.4): InvalidStateError outside read/write mode. -/
def remove (st : Store) (m : Mode) (index : Nat) : Except Err Store :=
  if m != .readWrite then .error .invalidState
  else .ok { st with items := st.items.eraseIdx index }

/-- `items.clear()` (HTML §6.11.4): in read/write mode only. -/
def clear (st : Store) (m : Mode) : Store := if m != .readWrite then st else { st with items := [] }

/-- The item ids of the list a `DataTransfer` shows (`items.length`, the indexed getter). -/
def itemIds (st : Store) (m : Mode) : List Nat := if m == .disabled then [] else st.items.map (·.id)

/-- `kind` and `type` of an item object (HTML §6.11.5): "" in disabled mode or once the item
left the list. -/
def kindOf (st : Store) (m : Mode) (id : Nat) : String :=
  if m == .disabled then "" else
  match st.items.find? (·.id == id) with
  | some i => if i.file then "file" else "string"
  | none => ""

def typeOf (st : Store) (m : Mode) (id : Nat) : String :=
  if m == .disabled then "" else ((st.items.find? (·.id == id)).map (·.type)).getD ""

/-- `getAsString` (the data, when the callback runs) and `getAsFile` (the file number). -/
def itemString? (st : Store) (m : Mode) (id : Nat) : Option String :=
  if !m.readable then none else
  match st.items.find? (·.id == id) with
  | some i => if i.file then none else some i.data
  | none => none

def itemFile? (st : Store) (m : Mode) (id : Nat) : Option Nat :=
  if !m.readable then none else
  match st.items.find? (·.id == id) with
  | some i => if i.file then some i.fileId else none
  | none => none

/-- `files` (HTML §6.11.3): the file items, in read/write and read-only mode. -/
def files (st : Store) (m : Mode) : List Nat :=
  if !m.readable then [] else (st.items.filter (·.file)).map (·.fileId)

/-- The `effectAllowed` setter: in read/write mode, a valid value. -/
def setEffectAllowed (st : Store) (m : Mode) (v : String) : Store :=
  if m == .readWrite && effectsAllowed.contains v then { st with effectAllowed := v } else st

/-- The `dropEffect` setter: a valid value, in any mode. -/
def setDropEffect (current v : String) : String := if dropEffects.contains v then v else current

/-- What Lean's drag code reads after a drag event (`DOM.DragDrop.Echo`): `effectAllowed`,
`dropEffect`, and "1" when the store has a "text/plain" text item. -/
def echo (st : Store) (dropEffect : String) : String :=
  st.effectAllowed ++ " " ++ dropEffect ++ " " ++ (if (stringItem? st "text/plain").isSome then "1" else "0")

/-! ### The state as JSON text -/

private def num (n : Nat) : Json := .number (toString n)
private def natOf? (j : Json) : Option Nat := match j with
  | .number s => s.toNat?
  | _ => none

def Item.toJson (i : Item) : Json :=
  .object [("i", num i.id), ("f", .bool i.file), ("t", .string i.type), ("d", .string i.data), ("n", num i.fileId)]

def Item.ofJson? (j : Json) : Option Item := do
  let id ← (j.field? "i").bind natOf?
  let type ← j.getString? "t"
  pure { id, type, file := (j.getBool? "f").getD false, data := (j.getString? "d").getD "",
         fileId := ((j.field? "n").bind natOf?).getD 0 }

def Store.toJson (st : Store) : Json :=
  .object [("items", .array (st.items.map Item.toJson)), ("ea", .string st.effectAllowed), ("next", num st.next)]

def Store.ofJson (j : Json) : Store :=
  { items := ((j.getArray? "items").getD []).filterMap Item.ofJson?,
    effectAllowed := (j.getString? "ea").filter (effectsAllowed.contains ·) |>.getD "none",
    next := ((j.field? "next").bind natOf?).getD 1 }

/-- One request of the prelude (the module text). -/
def serveJson (req : Json) : Json :=
  let st := ((req.field? "store").map Store.ofJson).getD {}
  let m := Mode.ofName ((req.getString? "mode").getD "")
  let de := (req.getString? "dropEffect").getD "none"
  let args := (req.getArray? "args").getD []
  let s := fun (k : Nat) => ((args[k]?).bind Json.asString?).getD ""
  let n := fun (k : Nat) => ((args[k]?).bind natOf?).getD 0
  let ok := fun (st : Store) (de : String) (v : Json) =>
    Json.object [("store", st.toJson), ("dropEffect", .string de), ("value", v)]
  let fail := fun (e : Err) => Json.object [("error", .string e.name)]
  let strs := fun (xs : List String) => Json.array (xs.map .string)
  let nums := fun (xs : List Nat) => Json.array (xs.map num)
  let optNum := fun (o : Option Nat) => match o with | some k => num k | none => .null
  match (req.getString? "op").getD "" with
  -- a new store of a drag (`dragstart`): `effectAllowed` "uninitialized", the dragged
  -- element's items (`DOM.DragDrop.initialItems`, pairs of a format and the data)
  | "newDrag" =>
    let st : Store := { effectAllowed := "uninitialized" }
    let st := args.foldl (fun st a => match a with
      | .array [.string t, .string d] => setData st .readWrite t d
      | _ => st) st
    ok st de .null
  | "setData" => ok (setData st m (s 0) (s 1)) de .null
  | "getData" => ok st de (.string (getData st m (s 0)))
  | "clearData" => ok (clearData st m (if args.isEmpty then none else some (s 0))) de .null
  | "types" => ok st de (strs (types st m))
  | "items" => ok st de (nums (itemIds st m))
  | "add" => match addString st m (s 0) (s 1) with
    | .ok (st, id) => ok st de (optNum id)
    | .error e => fail e
  | "addFile" => let (st, id) := addFile st m (n 0) (s 1); ok st de (optNum id)
  | "remove" => match remove st m (n 0) with
    | .ok st => ok st de .null
    | .error e => fail e
  | "clear" => ok (clear st m) de .null
  | "kind" => ok st de (.string (kindOf st m (n 0)))
  | "type" => ok st de (.string (typeOf st m (n 0)))
  | "itemString" => ok st de (match itemString? st m (n 0) with | some d => .string d | none => .null)
  | "itemFile" => ok st de (optNum (itemFile? st m (n 0)))
  | "files" => ok st de (nums (files st m))
  | "setEffectAllowed" => ok (setEffectAllowed st m (s 0)) de .null
  | "setDropEffect" => ok st (setDropEffect de (s 0)) .null
  | "echo" => ok st de (.string (echo st de))
  | _ => fail .notSupported

/-- The `node_query` op of the prelude's `DataTransfer` (`Hosts.Page.dataTransferOp`). -/
def serve (q : String) : String :=
  match parseJson? q with
  | some req => (serveJson req).toString
  | none => (Json.object [("error", .string "SyntaxError")]).toString

/-! ### Checks -/

#guard normalize "Text" == "text/plain" && normalize "URL" == "text/uri-list" && normalize "Text/HTML" == "text/html"
#guard firstUrl "# c\r\n\r\nhttps://a.example/1\r\nhttps://b.example/" == "https://a.example/1"
#guard getData (setData {} .readWrite "text/uri-list" "#x\nhttps://a.example/1") .readOnly " url " == ""
#guard getData (setData {} .readWrite "text/uri-list" "#x\nhttps://a.example/1") .readOnly "URL" == "https://a.example/1"
#guard getData (setData {} .readWrite "Text" "hi") .protectedMode "text" == ""
#guard getData (setData {} .readWrite "Text" "hi") .readOnly "text" == "hi"
#guard types (setData {} .protectedMode "text" "hi") .readWrite == []
#guard types ((addFile (setData {} .readWrite "text" "hi") .readWrite 3 "image/png").1) .readWrite == ["text/plain", "Files"]
#guard types (setData {} .readWrite "text" "hi") .disabled == []
#guard (addString (setData {} .readWrite "text" "a") .readWrite "b" "TEXT/PLAIN" |>.toOption) == none
#guard (remove {} .readOnly 0 |>.toOption) == none
#guard echo (setData { effectAllowed := "copyMove" } .readWrite "text" "x") "move" == "copyMove move 1"
#guard (serve "{\"op\":\"newDrag\",\"args\":[[\"text/plain\",\"hi\"]]}").startsWith "{\"store\""
#guard serve "{\"op\":\"getData\",\"mode\":\"ro\",\"args\":[\"text\"],\"store\":{\"items\":[{\"i\":1,\"t\":\"text/plain\",\"d\":\"hi\"}],\"ea\":\"copy\",\"next\":2}}"
  == "{\"store\":{\"items\":[{\"i\":1,\"f\":false,\"t\":\"text/plain\",\"d\":\"hi\",\"n\":0}],\"ea\":\"copy\",\"next\":2},\"dropEffect\":\"none\",\"value\":\"hi\"}"

/-- Kind: correctness theorem. Says: no operation changes the item list outside read/write
mode (`setData`, `clearData`, `clear`). Does not say: anything about `dropEffect`, which may be
set in every mode. -/
theorem setData_not_rw (st : Store) (m : Mode) (f d : String) (h : m ≠ .readWrite) :
    setData st m f d = st := by
  unfold setData; simp [h]

theorem clear_not_rw (st : Store) (m : Mode) (h : m ≠ .readWrite) : clear st m = st := by
  unfold clear; simp [h]

/-- Kind: correctness theorem. Says: in disabled mode the list and `types` are empty. -/
theorem disabled_empty (st : Store) : itemIds st .disabled = [] ∧ types st .disabled = [] := by
  simp [itemIds, types]

end L4Factoidal.HTML.DataTransfer
