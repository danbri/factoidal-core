/-
L4Factoidal.MathML.FromXml — Content MathML markup into the `Expr`
`Core.lean` evaluates.

Spec: MathML 3.0 (2nd Ed.) Chapter 4, Content Markup.

The XML is read by the project's own verified parser
(`L4Factoidal.XML.Parser`), not by a hand-rolled tag scanner. That
matters for the same reason it matters everywhere else in this tree:
entity references, CDATA, comments and attribute normalisation are the
parser's job, and a second, looser reader of the same syntax is a
second set of bugs.

## What a `<cn>` holds

Three forms, and they are not interchangeable:

  * default / `type="integer"` — a decimal integer;
  * `type="real"` — a decimal, possibly in E-notation, read as an
    EXACT rational (`3.14` is `157/50`, never a float);
  * `type="rational"` — two numbers separated by `<sep/>`.

A `<cn>` this module cannot read yields `none`, which the evaluator
reports as an undefined value rather than a zero.
-/
import L4Factoidal.MathML.Core
import L4Factoidal.MathML.Symbols
import L4Factoidal.XML.NamespaceView

namespace L4Factoidal.MathML

open L4Factoidal.XML

/-- Helpers consume the namespace-resolved vocabulary projection, not raw XML.
Foreign names retain their namespace marker and must never be prefix-stripped. -/
def localName (tag : String) : String := tag

def mathmlNamespace : String := "http://www.w3.org/1998/Math/MathML"

/-- The element children of a node, in order. Text between elements is
    dropped here — in Content markup it is either whitespace or the
    character data of a leaf, which the leaf readers take
    themselves. -/
def elementChildren : Node → List Node
  | .element _ _ cs => cs.filter (fun c => match c with
      | .element _ _ _ => true
      | _              => false)
  | _ => []

/-- All character data directly under a node, concatenated. -/
def textOf : Node → String
  | .element _ _ cs => cs.foldl (fun acc c => match c with
      | .text t  => acc ++ t
      | .cdata t => acc ++ t
      | _        => acc) ""
  | .text t  => t
  | .cdata t => t
  | _        => ""

/-- The pieces a `<cn type="rational">` separates with `<sep/>`. -/
def sepParts : Node → List String
  | .element _ _ cs =>
      (cs.foldl (fun (acc, cur) c => match c with
        | .element t _ _ => if localName t == "sep" then (acc ++ [cur], "") else (acc, cur)
        | .text t        => (acc, cur ++ t)
        | .cdata t       => (acc, cur ++ t)
        | _              => (acc, cur)) ([], "")).1
        ++ [(cs.foldl (fun (acc, cur) c => match c with
              | .element t _ _ => if localName t == "sep" then (acc ++ [cur], "") else (acc, cur)
              | .text t        => (acc, cur ++ t)
              | .cdata t       => (acc, cur ++ t)
              | _              => (acc, cur)) ([], "")).2]
  | _ => []


def attrOf (name : String) : Node → Option String
  | .element _ attrs _ => (attrs.find? (fun a => localName a.name == name)).map (·.value)
  | _ => none

private def trim (s : String) : String :=
  String.ofList ((s.toList.dropWhile (·.isWhitespace)).reverse.dropWhile (·.isWhitespace)).reverse

/-- Read a decimal numeral, with an optional fraction and an optional
    exponent, as an EXACT rational. `1.5e2` is `150`, not a float that
    happens to print that way. -/
def decimalToRat (s : String) : Option (Int × Int) :=
  let s := trim s
  let (mant, expPart) :=
    match s.toList.findIdx? (fun c => c == 'e' || c == 'E') with
    | some i => (String.ofList (s.toList.take i), String.ofList (s.toList.drop (i + 1)))
    | none   => (s, "")
  let exp : Int := if expPart == "" then 0 else (expPart.toInt?).getD 0
  if expPart != "" && (expPart.toInt?).isNone then none
  else
    let neg := mant.startsWith "-"
    let body := if neg || mant.startsWith "+" then String.ofList (mant.toList.drop 1) else mant
    let (ip, fp) := match body.splitOn "." with
      | [a]    => (a, "")
      | [a, b] => (a, b)
      | _      => (body, "")
    if ip == "" && fp == "" then none
    else if !(ip ++ fp).toList.all Char.isDigit then none
    else
      let digits := (ip ++ fp).toInt?.getD 0
      let scale : Int := exp - (fp.length : Int)
      let v : Int × Int :=
        if scale ≥ 0 then (digits * (10 : Int) ^ scale.toNat, 1)
        else (digits, (10 : Int) ^ scale.natAbs)
      some (normRat (if neg then -v.1 else v.1) v.2)

/-- Read one Content MathML node. `fuel` bounds the nesting; a
    document deeper than that is refused rather than looped over. -/
def exprOfFuel : Nat → Node → Option Expr
  | 0, _ => none
  | fuel + 1, n =>
  match n with
  | .element tag _ _ =>
      let ln := localName tag
      if ln == "math" || ln == "semantics" then
        match (elementChildren n).head? with
        | some c => exprOfFuel fuel c
        | none   => none
      else if ln == "cn" then
        match (attrOf "type" n).getD "integer" with
        | "rational" =>
            (match sepParts n with
             | [a, b] =>
                 match (trim a).toInt?, (trim b).toInt? with
                 | some x, some y => if y == 0 then none else some (.rat x y)
                 | _, _ => none
             | _ => none)
        | _ =>
            -- `integer` and `real` share a reader: an integer IS a
            -- decimal with no fraction, and reading them apart would
            -- reject `type="integer"` written as `42.0`.
            (decimalToRat (textOf n)).map (fun r =>
              if r.2 == 1 then Expr.int r.1 else Expr.rat r.1 r.2)
      -- §4.4.10.2 `<matrix>` is a list of `<matrixrow>`s; §4.4.10.1
      -- `<vector>` is a flat list. A `<matrix>` whose children are
      -- not all `<matrixrow>` is not read, rather than being read as
      -- a one-row matrix of whatever was there.
      else if ln == "matrix" then
        (let rws := (elementChildren n).map (fun r =>
           match r with
           | .element t _ _ =>
               if localName t == "matrixrow"
               then (elementChildren r).mapM (exprOfFuel fuel)
               else none
           | _ => none)
         (rws.mapM id).map Expr.mat)
      else if ln == "vector" then
        ((elementChildren n).mapM (exprOfFuel fuel)).map Expr.vec
      else if ln == "ci" then some (.sym (trim (textOf n)))
      -- MathML 3 section 4.2.3.1: a strict `csymbol` names a symbol of a content dictionary. Not
      -- applied, it is a truth value or `app "csymbol" [sym key]` (see `MathML/Strict.lean`); a
      -- symbol outside the table of `Symbols.lean` is not read.
      else if ln == "csymbol" then
        (match attrOf "cd" n with
         | some cd =>
             let name := trim (textOf n)
             if cd == "logic1" && name == "true" then some (.bool true)
             else if cd == "logic1" && name == "false" then some (.bool false)
             else (keyOf cd name).map (fun k => Expr.app "csymbol" [.sym k])
         | none => none)
      else if ln == "true" then some (.bool true)
      else if ln == "false" then some (.bool false)
      else if ln == "apply" then
        (match elementChildren n with
         | op :: rest =>
             -- The head: an operator element gives its name as the key; a `csymbol` with `cd` gives
             -- the key of that symbol; a `ci`, or a `csymbol` with no `cd`, gives its text as an
             -- identifier, and is refused when that text is a key of the table (it would be read
             -- as the operator).
             let ident (t : String) : Option String := if (symbolOf t).isNone then some t else none
             let fn? : Option String := match op with
               | .element t _ _ =>
                   let l := localName t
                   if l == "csymbol" then
                     (match attrOf "cd" op with
                      | some cd => keyOf cd (trim (textOf op))
                      | none    => ident (trim (textOf op)))
                   else if l == "ci" then ident (trim (textOf op))
                   else some l
               | _ => some ""
             -- `<degree>` wraps `root`'s index; it is passed as the
             -- FIRST argument, which is the shape `Core.eval` reads.
             let args := rest.map (fun c =>
               match c with
               | .element t _ _ =>
                   if localName t == "degree" then
                     match (elementChildren c).head? with
                     | some d => exprOfFuel fuel d
                     | none   => none
                   else exprOfFuel fuel c
               | _ => none)
             match fn?, args.mapM id with
             | some fn, some as => some (.app fn as)
             | _, _             => none
         | [] => none)
      else none
  | _ => none

/-- The most nested elements that `exprOf` reads; a deeper document is refused (`none`). -/
def maxDepth : Nat := 10000

/-- Read one Content MathML node, at most `maxDepth` elements deep. -/
def exprOf (n : Node) : Option Expr := exprOfFuel maxDepth n

/-- Parse a Content MathML document and read its expression. -/
def parseMathML (src : String) : Option Expr :=
  match parseNamespaceView src with
  | .error _ => none
  | .ok view => exprOf (view.forVocabulary mathmlNamespace)

end L4Factoidal.MathML
