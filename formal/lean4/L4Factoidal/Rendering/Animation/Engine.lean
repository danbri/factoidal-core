/-
L4Factoidal.Rendering.Animation.Engine: the animations of one page: the table of
effects and animations, the style change that starts, updates and cancels CSS
animations (CSS Animations 1 §4) and CSS transitions (CSS Transitions 1 §3), and the
animated values the cascade then takes (Web Animations 1 §5.4 "the effect stack").

The engine reads the page through `Access`: the computed style without animations
(`base`), the style of the last style change (`prev`, the before-change style), an
element's cascaded animation and transition longhands, the text of the page's sheets,
and the computed value of a specified value in an element's context. It answers with
the next state and the list of `Override`s: element, longhand, computed text, and
whether a transition wrote it. The cascade applies them above the author's normal
declarations (animations) or above everything (transitions): CSS Cascade 4 §6.1.

A page with no animation and no transition declaration makes no call here
(`State.idle`).
-/
import L4Factoidal.Rendering.Animation.Css
import L4Factoidal.Rendering.Animation.Model
import Std.Data.HashMap

namespace L4Factoidal.Rendering.Animation
open Fix (one)

/-- Where an animation is from (Web Animations 1 §5.4.1 composite order classes). -/
inductive Origin where
  | script
  | cssAnimation (name : String)
  | cssTransition (property : String)
  deriving DecidableEq, Repr, Inhabited

structure EffectRec where
  target : Option Nat := none
  pseudo : String := ""
  keyframes : List Keyframe := []
  /-- The keyframes as `getKeyframes()` shows them: the names a script gave, with values. -/
  shown : List (List (String × String)) := []
  composite : Composite := .replace
  timing : Timing := {}
  /-- The animation the effect is associated with. -/
  anim : Option Nat := none
  /-- The easing of a neutral keyframe at offset 0 (the element's timing function for a
  CSS animation). -/
  neutralEasing : Easing := .linear
  deriving Repr, Inhabited

structure AnimRec where
  player : Player := {}
  effect : Option Nat := none
  /-- Associated with the document timeline. -/
  timeline : Bool := true
  origin : Origin := .script
  /-- The owning element of a CSS animation or transition. -/
  owner : Option Nat := none
  /-- Creation order (composite order within a class). -/
  seq : Nat := 0
  idText : String := ""
  /-- A transition's start and end values, as computed text. -/
  fromText : String := ""
  toText : String := ""
  /-- Removed from the page: cancelled by style, never listed again. -/
  dead : Bool := false
  /-- The phase, the iteration and the active time (ms) when the events of a CSS animation
  or transition were last looked for (`phaseEvents`). -/
  phase : Phase := .idle
  iteration : Int := 0
  activeTime : Int := 0
  /-- The replace state (Web Animations 1 §5.5): 0 active, 1 removed (other animations
  cover every property of its effect: it is out of the effect stack and of the lists of
  animations), 2 persisted (a script asked to keep it: never removed). -/
  replace : Nat := 0
  /-- The `remove` event of a removed animation waits for its finish notification: the
  finish event comes first (§5.5: the remove event is scheduled at the timeline's time,
  the finish event at the earlier time the animation finished). -/
  removeDue : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- An animation or transition event for the page (CSS Animations 1 §4.2, CSS Transitions
1 §6): the type, the target element, the animation's name or the transition's property,
and the elapsed time in ms. -/
structure CssEvent where
  type : String
  target : Nat
  name : String
  elapsed : Int
  deriving DecidableEq, Repr, Inhabited

/-- An animated value for the cascade. -/
structure Override where
  node : Nat
  property : String
  value : String
  transition : Bool := false
  deriving DecidableEq, Repr, Inhabited

structure State where
  /-- The time of the document timeline, in ms. It moves only between tasks. -/
  now : Int := 0
  effects : Array EffectRec := #[]
  anims : Array AnimRec := #[]
  nextSeq : Nat := 0
  /-- The sheet text whose `@keyframes` rules are `rules`. -/
  sheet : String := ""
  rules : List (String × List Css.CssKeyframe) := []
  /-- The events of CSS animations and transitions not yet given to the page. -/
  events : Array CssEvent := #[]
  /-- An animation frame is asked for (`frameHandle`). -/
  frameAsked : Bool := false
  /-- The element and longhand pairs that an animation (not a transition) gave a value at
  the last style change: the before-change style holds those values, so a difference
  from the style without animations starts no transition there. -/
  lastAnimated : List (Nat × String) := []
  /-- The CSS animations and transitions that style has not cancelled or retired, by
  number: what a style change looks at, so that its work does not grow with the
  animations a page has had. -/
  liveCss : List Nat := []
  /-- The transitions that ran to their end since the last style change of their element:
  the element, the longhand and the end value. The before-change style of that longhand
  is the end value (CSS Transitions 1 §3: a completed transition is no longer in the
  style), not the value the kept style had while the transition still ran; without this
  a transition that ended between two style changes would start again from its last
  sampled value. By element (a longhand and its end value, at most one entry a transition,
  so at most `maxAnimations` in all): a read and a removal are of one element's entries. -/
  ended : Std.HashMap Nat (List (String × String)) := {}
  deriving Inhabited

/-- What the engine reads of the page at a style change. -/
structure Access where
  connected : Nat → Bool
  /-- The computed text of a longhand of an element, without animations; none for a
  property the engine does not compute. -/
  base : Nat → String → Option String
  /-- The same at the last style change, with the animations of then (the before-change
  style); none also for an element that had no style then. -/
  prev : Nat → String → Option String
  /-- Longhands of an element whose computed text may differ between `prev` and `base`:
  every one that differs is here when it is a property of the layout profile or one the
  element's rules or `style` attribute declare, then or now. -/
  changed : Nat → List String
  /-- The computed text of a specified value of a longhand in the element's context. -/
  compute : Nat → String → String → Option String
  /-- The element's cascaded animation and transition longhands. -/
  decls : Nat → List (String × String)
  /-- The elements that have such declarations. -/
  candidates : List Nat
  /-- The text of the page's style sheets. -/
  sheet : Unit → String
  /-- The longhands of a property name: those of a shorthand, or the name itself. -/
  longhands : String → List String := fun p => [p]

namespace State

/-- No animation exists: a style change with no animation declaration has nothing to do. -/
def idle (s : State) : Bool := s.anims.all (·.dead)

def effectOf (s : State) (a : AnimRec) : Option EffectRec := a.effect.bind (s.effects[·]?)

/-- The timeline time of an animation. -/
def tl (s : State) (a : AnimRec) : Option Int := if a.timeline then some s.now else none

/-- Web Animations 1 §4.6.4: the associated effect end; 0 with no effect. -/
def effEnd (s : State) (a : AnimRec) : Ext :=
  match s.effectOf a with
  | some e => e.timing.endTime
  | none => .fin 0

/-- The progress of an animation's effect now (Web Animations 1 §4.10.1); none when the
effect is not in effect. -/
def progressOf (s : State) (a : AnimRec) : Option Int :=
  match s.effectOf a with
  | some e => e.timing.progress (a.player.currentTime (s.tl a)) (a.player.rate < 0)
  | none => none

def setPlayer (s : State) (i : Nat) (p : Player) : State :=
  { s with anims := s.anims.modify i fun a => { a with player := p } }

end State

/-! ## Animation types of properties -/

/-- Properties that do not animate (CSS Animations 1 §3: the animation properties; CSS
Writing Modes 4 §2: `direction`, `unicode-bidi`). -/
def animatable (property : String) : Bool :=
  !(property.startsWith "animation" || property.startsWith "transition"
    || property == "direction" || property == "unicode-bidi")

/-- The animation type of a property beyond its value's shape. -/
def kindOf (property : String) : Value.Kind :=
  if ["width", "height", "min-width", "min-height", "max-width", "max-height", "padding-top", "padding-right",
      "padding-bottom", "padding-left", "border-top-width", "border-right-width", "border-bottom-width",
      "border-left-width", "font-size", "line-height", "border-spacing", "flex-basis", "outline-width",
      "column-width", "column-gap", "row-gap", "perspective", "shape-margin", "flex-grow", "flex-shrink", "tab-size", "text-decoration-thickness",
      "block-size", "inline-size", "min-block-size", "min-inline-size", "max-block-size", "max-inline-size",
      "padding-block-start", "padding-block-end", "padding-inline-start", "padding-inline-end",
      "stroke-width", "stroke-miterlimit", "r", "rx", "ry", "font-size-adjust", "zoom",
      "contain-intrinsic-width", "contain-intrinsic-height",
      "scroll-padding-top", "scroll-padding-right", "scroll-padding-bottom", "scroll-padding-left",
      "font-stretch", "font-width"].contains property then .nonNegative
  else if ["z-index", "order", "math-depth"].contains property then .integer
  else if ["column-count", "orphans", "widows"].contains property then .positiveInteger
  else if ["opacity", "fill-opacity", "stroke-opacity", "stop-opacity", "flood-opacity",
      "shape-image-threshold"].contains property then .unit
  else if property == "font-weight" then .fontWeight
  else if property == "visibility" then .visibility
  else if property == "transform" then .transformList
  else if property == "filter" || property == "backdrop-filter" then .filterList
  else if property == "box-shadow" then .shadowList 4
  else if property == "text-shadow" then .shadowList 3
  else if property == "translate" then .translate
  else if property == "scale" then .scale
  else if property == "rotate" then .rotate
  else if ["border-image-slice", "border-image-width", "border-image-outset", "mask-border-slice",
      "mask-border-width", "mask-border-outset"].contains property then .sides
  else if property == "grid-template-columns" || property == "grid-template-rows" then .gridTracks
  else if ["background-position", "background-position-x", "background-position-y", "background-size",
      "mask-position", "mask-size", "-webkit-mask-position", "-webkit-mask-size", "stroke-dasharray"].contains property then .repeatable
  else if property == "aspect-ratio" then .ratio
  else if property == "font-style" then .fontStyle
  else if ["column-rule-color", "column-rule-width", "row-rule-color", "row-rule-width"].contains property then .gapList
  else if ["border-top-left-radius", "border-top-right-radius", "border-bottom-left-radius",
      "border-bottom-right-radius"].contains property then .radius
  else if property.startsWith "corner-" && property.endsWith "-shape" then .cornerShape
  else if property == "transform-origin" then .origin
  else if property == "letter-spacing" then .zeroWord "normal" true
  else if property == "word-spacing" then .zeroWord "normal" false
  else if property == "vertical-align" then .zeroWord "baseline" false
  else if property == "offset-rotate" then .offsetRotate
  else if property == "clip-path" || property == "shape-outside" || property == "offset-path" then .shape
  -- images, counters and the clip margin do not interpolate (CSS Images 3 §6, CSS Lists 3 §4)
  else if ["border-image-source", "mask-border-source", "list-style-image", "background-image", "mask-image",
      "-webkit-mask-image", "content", "cursor", "counter-increment", "counter-reset", "counter-set",
      "overflow-clip-margin"].contains property then .discrete
  else if property == "display" || property == "overlay" then .avoid "none"
  else if property == "content-visibility" then .avoid "hidden"
  else .generic

/-- The list properties whose components are not below 0 (CSS Backgrounds 3 §3.9
`background-size`, CSS Masking 1 `mask-size`, SVG 2 `stroke-dasharray`): an animated value
past an end is clamped. -/
def nonNegativeList (property : String) : Bool :=
  ["background-size", "mask-size", "-webkit-mask-size", "stroke-dasharray"].contains property

/-- The properties whose computed value is a line width (CSS Backgrounds 3 §4.3, CSS UI 4
§5.2, CSS Gaps 1 §3): an animated value of one is snapped as a declared one is
(`Value.snapWidths`). -/
def lineWidth (property : String) : Bool :=
  ["border-top-width", "border-right-width", "border-bottom-width", "border-left-width", "outline-width",
   "column-rule-width", "row-rule-width"].contains property

/-- A value with each `currentcolor` as the element's colour: `currentcolor` computes to
itself (CSS Color 4 §4.5) and is the used colour of `color`, so a value with it
interpolates with a colour as that colour does. `color` itself has no `currentcolor`. -/
def withCurrentColor (ac : Access) (e : Nat) (property : String) (v : Value) : Value :=
  -- a `drop-shadow()` that names no colour has `currentcolor`
  let v := if property == "filter" || property == "backdrop-filter" then Value.dropShadowColors v else v
  if property == "color" || !v.contains (.ident "currentcolor") then v
  else match (ac.base e "color").map Value.parse with
    | some [c] => v.map fun t => if t == .ident "currentcolor" then c else t
    | _ => v

/-- Kind: zero cost and identity. Says: a value with no `currentcolor` is itself, whatever
the element's colour (it is not read). -/
theorem withCurrentColor_plain (ac : Access) (e : Nat) (property : String) (v : Value)
    (h : v.contains (.ident "currentcolor") = false) (hf : property ≠ "filter") (hb : property ≠ "backdrop-filter") :
    withCurrentColor ac e property v = v := by
  have e1 : (property == "filter") = false := beq_eq_false_iff_ne.mpr hf
  have e2 : (property == "backdrop-filter") = false := beq_eq_false_iff_ne.mpr hb
  unfold withCurrentColor
  simp only [e1, e2, Bool.or_self, Bool.false_eq_true, if_false]
  rw [h]
  simp

/-! ## The style change -/

/-- The `@keyframes` rules of the page's sheets, read again only when the text changed. -/
def withSheet (s : State) (text : String) : State :=
  if text == s.sheet then s else { s with sheet := text, rules := Css.keyframesOf text }

/-- The most animations, and the most effects, the state of one page holds, counting
those that ended (none is freed while the page lives). At the bound the page makes no new
one: the script constructors and `Element.animate` throw (`Api.createEffect`,
`Api.createAnim`), and a CSS animation or transition does not start
(`updateAnimations`, `startTransition`). The work of a style change and of a frame is a
pass over these records, so it is bounded with them. -/
def maxAnimations : Nat := 65536

/-- The page is at the bound of `maxAnimations`: nothing more is added. -/
def State.full (s : State) : Bool := s.anims.size ≥ maxAnimations || s.effects.size ≥ maxAnimations

/-- The index of the effect of a new record. -/
def addEffect (s : State) (e : EffectRec) : State × Nat :=
  ({ s with effects := s.effects.push e }, s.effects.size)

/-- Kind: resource bound (one step). Says: a new effect is one more record, and the
animations stay as they were. -/
theorem addEffect_size (s : State) (e : EffectRec) :
    (addEffect s e).1.effects.size = s.effects.size + 1 ∧ (addEffect s e).1.anims.size = s.anims.size := by
  simp [addEffect]

def addAnim (s : State) (a : AnimRec) : State × Nat :=
  let i := s.anims.size
  let s := { s with anims := s.anims.push { a with seq := s.nextSeq }, nextSeq := s.nextSeq + 1,
                    liveCss := if a.owner.isSome then i :: s.liveCss else s.liveCss }
  let s := match a.effect with
    | some e => { s with effects := s.effects.modify e fun r => { r with anim := some i } }
    | none => s
  (s, i)

/-- Kind: resource bound (one step). Says: a new animation is one more record, and no
effect is added. So a state whose additions are all made when it is not `full` never
holds more than `maxAnimations` animations or effects. -/
theorem addAnim_size (s : State) (a : AnimRec) :
    (addAnim s a).1.anims.size = s.anims.size + 1 ∧ (addAnim s a).1.effects.size = s.effects.size := by
  unfold addAnim
  cases a.effect <;> simp

/-- Cancel an animation of style and take it off the page. -/
def kill (s : State) (i : Nat) : State :=
  { s with liveCss := s.liveCss.erase i
           anims := s.anims.modify i fun a =>
      { a with player := a.player.cancel (s.tl a) (s.effEnd a), dead := true } }

/-- The animations of class `pick` owned by element `e`, by index. -/
def owned (s : State) (e : Nat) (pick : Origin → Bool) : List Nat :=
  (s.liveCss.filter fun i =>
    match s.anims[i]? with
    | some a => !a.dead && a.owner == some e && pick a.origin
    | none => false).reverse

def isCssAnimation : Origin → Bool
  | .cssAnimation _ => true
  | _ => false

def isCssTransition : Origin → Bool
  | .cssTransition _ => true
  | _ => false

/-- CSS Animations 1 §4: the animations of element `e` follow its `animation-name` list:
a name with a `@keyframes` rule and no animation yet starts one (playing, paused when
`animation-play-state` says so); an animation whose name left the list, or whose element
left the document, is cancelled; one that stays takes the current timing and keyframes
and follows `animation-play-state`.

The `@keyframes` rules are those of the state (`withSheet`). A name that they do not have makes
the state read the sheets again first: a style change of some elements (`styleChangeOn`) does
not read them, and the state of a page that had no animation and no animation declaration at
its first style change has never read them (the host makes no style change then:
`Page.Host.measureNow`). Until 2026-12-04 such a page started no CSS animation after a later
`class` or `style` write (https://github.com/danbri/factoidal-core/issues/1400). -/
def updateAnimations (s : State) (ac : Access) (e : Nat) : State := Id.run do
  let specs := if ac.connected e then Css.animations (ac.decls e) else []
  let mut s := s
  let mut free := owned s e isCssAnimation
  for spec in specs do
    if (s.rules.lookup spec.name).isNone then s := withSheet s (ac.sheet ())
    let rule := s.rules.reverse.lookup spec.name
    let existing := free.find? fun i => match s.anims[i]? with
      | some a => a.origin == .cssAnimation spec.name
      | none => false
    match existing, rule with
    | some i, some ks =>
      free := free.erase i
      let a := s.anims[i]!
      -- the current timing and keyframes
      if let some ei := a.effect then
        let kfs := Css.toKeyframes spec.easing ks
        s := { s with effects := s.effects.modify ei fun r =>
          { r with timing := spec.timing, keyframes := kfs, composite := spec.composite, neutralEasing := spec.easing } }
      let a := s.anims[i]!
      let tl := s.tl a
      let eff := s.effEnd a
      let pausedNow := a.player.pending == .pause || a.player.playState tl eff == .paused
      if spec.paused && !pausedNow then
        s := s.setPlayer i ((a.player.pause tl eff).toOption.getD a.player)
      else if !spec.paused && pausedNow then
        s := s.setPlayer i ((a.player.play tl eff false).toOption.getD a.player)
    | some i, none => free := free.erase i; s := kill s i
    | none, some ks =>
      -- at the bound of `maxAnimations` the animation does not start
      if s.full then continue
      let rec_ : EffectRec := {
        target := some e, keyframes := Css.toKeyframes spec.easing ks,
        composite := spec.composite, timing := spec.timing, neutralEasing := spec.easing }
      let (s1, ei) := addEffect s rec_
      let (s2, i) := addAnim s1 { effect := some ei, origin := .cssAnimation spec.name, owner := some e }
      s := s2
      let a := s.anims[i]!
      let tl := s.tl a
      let eff := s.effEnd a
      let p := (a.player.play tl eff true).toOption.getD a.player
      let p := if spec.paused then (p.pause tl eff).toOption.getD p else p
      s := s.setPlayer i p
    | none, none => pure ()
  for i in free do s := kill s i
  return s

/-- A new transition of `property` on `e` from `before` to `after` (computed text): the
keyframes `from` and `to`, fill `backwards`, playing (CSS Transitions 2 §5). -/
def startTransition (s : State) (e : Nat) (property before after : String) (spec : Css.TransitionSpec) : State :=
  -- at the bound of `maxAnimations` the transition does not start
  if s.full then s else
  -- CSS Transitions 2 §5: the timing function is the effect's; the two keyframes are linear
  let timing : Timing := { delay := spec.delay, duration := some (.fin spec.duration), fill := .backwards, easing := spec.easing }
  let (s, ei) := addEffect s { target := some e, keyframes := Effect.fromTo property before after, timing }
  let rec_ : AnimRec := {
    effect := some ei, origin := .cssTransition property, owner := some e,
    fromText := before, toText := after }
  let (s, i) := addAnim s rec_
  let a := s.anims[i]!
  s.setPlayer i ((a.player.play (s.tl a) (s.effEnd a) true).toOption.getD a.player)

/-- Kind: defined refusal at the bound. Says: on a page at its bound of animations a
transition does not start: the state is unchanged. -/
theorem startTransition_full (s : State) (e : Nat) (property before after : String) (spec : Css.TransitionSpec)
    (h : s.full = true) : startTransition s e property before after spec = s := by
  simp [startTransition, h]

/-- The longhands that the keyframes of an effect give a value (a shorthand counts as its
longhands). -/
def targetLonghands (e : EffectRec) : List String :=
  ((Effect.properties e.keyframes).flatMap fun p =>
    let ls := Css.longhandsOf p
    if ls.isEmpty then [p] else ls).eraseDups

/-- The longhands that the animations of scripts (not CSS animations, not transitions)
give a value now, by target element: one pass over the animations. Both the before-change
and the after-change style of an element hold those values (Web Animations 1 §5.4.5: an
animation's value is above the author's declarations), so a declared value that changes
under one starts no transition (web-animations `style-change-events.html`). -/
def scriptAnimated (s : State) : Std.HashMap Nat (List String) :=
  s.anims.foldl (fun m a =>
    if a.dead || a.replace == 1 || a.origin != .script then m else
    match s.effectOf a with
    | some e =>
      (match e.target, s.progressOf a with
        | some t, some _ => m.insert t (targetLonghands e ++ m.getD t [])
        | _, _ => m)
    | none => m) {}

/-- Kind: cost (a page that does not use the feature pays nothing). Says: with no
animation at all, no element has a script-animated longhand. -/
theorem scriptAnimated_none (s : State) (h : s.anims = #[]) : (scriptAnimated s).isEmpty = true := by
  simp [scriptAnimated, h]

/-- CSS Transitions 1 §3 "starting of transitions" for element `e`: for each property
with a matching transition whose computed value changed since the last style change, a
transition from the old value to the new one, when they interpolate (or the transition
allows discrete values) and the duration and delay give it time; a running transition
whose end value is no longer the property's value is cancelled, and replaced from the
current value when the new value interpolates with it. -/
def updateTransitions (s : State) (ac : Access) (e : Nat) (scripted : List String := []) : State := Id.run do
  let connected := ac.connected e
  -- a transition of a shorthand is one of each of its longhands (CSS Transitions 1 §2.1)
  let specs := (if connected then Css.transitions (ac.decls e) else []).flatMap fun t =>
    if t.property == "all" || t.property == "none" then [t]
    else (ac.longhands t.property).map fun l => { t with property := l }
  let mut s := s
  let running := owned s e isCssTransition
  -- running transitions: keep, cancel or replace
  for i in running do
    let a := s.anims[i]!
    let property := match a.origin with
      | .cssTransition p => p
      | _ => ""
    let spec := Css.transitionFor specs property
    let after := if connected then ac.base e property else none
    match spec, after with
    | some sp, some after =>
      if a.toText == after then
        -- still going to this value (a frame retires it after its end: `tick`)
        pure ()
      else
        let current := (ac.prev e property).getD a.toText
        s := kill s i
        let kind := kindOf property
        if current != after && (Value.interpolable kind (withCurrentColor ac e property (Value.parse current))
              (withCurrentColor ac e property (Value.parse after)) || sp.allowDiscrete)
            && sp.duration + sp.delay > 0 then
          s := startTransition s e property current after sp
    | _, _ => s := kill s i
  if specs.isEmpty then return s
  -- new transitions: properties whose value changed
  let stillRunning : List String := (owned s e isCssTransition).filterMap fun i =>
    match (s.anims[i]?).map (·.origin) with
    | some (Origin.cssTransition p) => some p
    | _ => none
  -- CSS Transitions 1 §3: the before-change and after-change styles both hold the values
  -- of animations, so a property an animation gave a value starts no transition
  let animatedBefore := (s.lastAnimated.filter (·.1 == e)).map (·.2)
  -- the properties to look at: those the element's transitions name, and, when one of them
  -- is `all`, those whose value is known to differ (found only then: it compares the two
  -- styles of the element)
  let named := specs.filterMap fun t => if t.property == "all" || t.property == "none" then none else some t.property
  let others := if specs.any (·.property == "all") then ac.changed e else []
  for property in (named ++ others).eraseDups do
    if !animatable property || stillRunning.contains property || animatedBefore.contains property
        || scripted.contains property then continue
    let some sp := Css.transitionFor specs property | continue
    -- the before-change value: the end value of a transition of the longhand that ran to
    -- its end since the element's last style change, else the kept style's value
    let ended := (s.ended.getD e []).lookup property
    let some before := ended.orElse (fun _ => ac.prev e property) | continue
    let some after := ac.base e property | continue
    if before == after then continue
    if sp.duration + sp.delay ≤ 0 then continue
    let kind := kindOf property
    if Value.interpolable kind (withCurrentColor ac e property (Value.parse before))
        (withCurrentColor ac e property (Value.parse after)) || sp.allowDiscrete then
      s := startTransition s e property before after sp
  return s

/-- Web Animations 1 §5.4.1 composite order: transitions, then CSS animations, then
script animations, each by creation. -/
def orderKey (a : AnimRec) : Nat × Nat :=
  (match a.origin with | .cssTransition _ => 0 | .cssAnimation _ => 1 | .script => 2, a.seq)

def orderLE (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- The animations with an effect whose target `keep` holds of, in composite order. -/
def ordered (s : State) (keep : Nat → Bool := fun _ => true) : List (Nat × AnimRec) :=
  let live := (List.range s.anims.size).filterMap fun i =>
    match s.anims[i]? with
    | some a =>
      -- (a removed animation is in no effect stack: Web Animations 1 §5.5)
      if a.dead || a.replace == 1 then none
      else match (s.effectOf a).bind (·.target) with
        | some t => if keep t then some (i, a) else none
        | none => none
    | none => none
  live.mergeSort fun x y => orderLE (orderKey x.2) (orderKey y.2)

/-- The text of an animated value for the cascade: a transform's matrices keep six
significant digits (their small entries matter). -/
def overrideText (property : String) (v : Value) : String :=
  if kindOf property == .transformList then Value.toTextPrecise v
  else if lineWidth property then Value.toText (Value.snapWidths v)
  else if nonNegativeList property then Value.toText (v.map Value.clampTok0) else Value.toText v

/-- Web Animations 1 §5.4.2 the effect stack: each animation in composite order gives
the value of each property of its keyframes at its progress, over the value below it
(the computed style without animations at the bottom). The answer is the top of each
stack. `keep` picks the target elements: the stack of an
element reads that element's animations alone, so the answer for some elements is the
part of the whole answer on those elements. -/
def overridesWhere (s : State) (ac : Access) (keep : Nat → Bool) : List Override := Id.run do
  let mut stack : Std.HashMap (Nat × String) (Value × Bool) := {}
  let mut keys : Array (Nat × String) := #[]
  for (_, a) in ordered s (fun t => ac.connected t && keep t) do
    let some eff := s.effectOf a | continue
    let some e := eff.target | continue
    let some p := s.progressOf a | continue
    for property in Effect.properties eff.keyframes do
      if !animatable property then continue
      let underlying : Value ← match stack[(e, property)]? with
        | some (v, _) => pure v
        | none =>
          -- a property the engine does not compute is not animated
          let some baseText := ac.base e property | continue
          pure (withCurrentColor ac e property (Value.parse baseText))
      let compute := fun (text : String) =>
        (ac.compute e property text).map fun t => withCurrentColor ac e property (Value.parse t)
      match Effect.value eff.keyframes eff.composite property (kindOf property) p underlying compute eff.neutralEasing with
      | some v =>
        if !stack.contains (e, property) then keys := keys.push (e, property)
        stack := stack.insert (e, property) (v, isCssTransition a.origin)
      | none => pure ()
  return keys.toList.filterMap fun k =>
    (stack[k]?).map fun (v, t) => { node := k.1, property := k.2, transition := t, value := overrideText k.2 v }

/-! ## Replaced animations (Web Animations 1 §5.5)

A script that starts a filling animation each time something happens (a pointer move, a
tick) would keep every one of them for ever: each still has a value in the effect stack.
The specification removes an animation once it is finished and other finished animations
above it give a value to every property of its effect: it leaves the effect stack and the
lists of animations, and a `remove` event tells its script. -/

/-- Replaceable (§5.5): made by a script (not prescribed by markup), finished, not removed,
on the document timeline, with an effect that is in effect and has a target. -/
def replaceable (s : State) (a : AnimRec) : Bool :=
  !a.dead && a.origin == .script && a.replace != 1 && a.timeline &&
  a.player.playState (s.tl a) (s.effEnd a) == .finished &&
  (match s.effectOf a with
    | some e => e.target.isSome && (s.progressOf a).isSome
    | none => false)

/-- The animations to remove now: each replaceable animation in the active replace state
whose target is in the document and for each of whose properties a replaceable animation
of the same target, higher in composite order, has a value. -/
def replaced (s : State) (connected : Nat → Bool := fun _ => true) : List Nat :=
  let cands := (List.range s.anims.size).filterMap fun i =>
    match s.anims[i]? with
    | some a =>
      if replaceable s a then
        match s.effectOf a with
        | some e =>
          (match e.target with
            | some t => if connected t then some (i, t, e.pseudo, orderKey a, targetLonghands e) else none
            | none => none)
        | none => none
      else none
    | none => none
  -- by target: an animation is compared with those of its own target only (a page with a
  -- finished animation on each of many elements does not compare them all with each other)
  let byTarget : Std.HashMap Nat (List (String × (Nat × Nat) × List String)) :=
    cands.foldl (fun m (_, t, pseudo, key, props) => m.insert t ((pseudo, key, props) :: m.getD t [])) {}
  (cands.filterMap fun (i, t, pseudo, key, props) =>
    let others := byTarget.getD t []
    if props.all fun p => others.any fun (pseudo', key', props') =>
        pseudo' == pseudo && !orderLE key' key && props'.contains p
    then some i else none).filter fun i => (s.anims[i]?).any (·.replace == 0)

/-- The `remove` event of an animation, with its current time and the timeline time. -/
def removeEvent (s : State) (a : AnimRec) : Act :=
  .event "remove" (a.player.currentTime (s.tl a)) (s.tl a)

/-- §5.5 "remove replaced animations": each one's replace state is removed, and a `remove`
event is queued for its script object: now when its finish event was sent already, else
after that one (`removeDue`: the finish notification steps send both, `Api.callAnim`). -/
def removeReplaced (s : State) (connected : Nat → Bool := fun _ => true) : State :=
  (replaced s connected).foldl (fun s i =>
    match s.anims[i]? with
    | some a =>
      let removed : AnimRec :=
        if a.player.finishedResolved then { a with replace := 1, player := a.player.emit (removeEvent s a) }
        else { a with replace := 1, removeDue := true }
      { s with anims := s.anims.set! i removed }
    | none => s) s

/-- Kind: bookkeeping (nothing else changes). Says: removing replaced animations makes no
animation and loses none. -/
theorem removeReplaced_size (s : State) (connected : Nat → Bool) :
    (removeReplaced s connected).anims.size = s.anims.size := by
  unfold removeReplaced
  generalize replaced s connected = l
  induction l generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases h : s.anims[i]? <;> simp [h]

/-- Kind: safety (a script's request holds). Says: only an animation in the active
replace state is among those to remove: one that is removed already is not removed
again (no second `remove` event), and one its script persisted is never removed. -/
theorem replaced_active (s : State) (connected : Nat → Bool) (i : Nat)
    (h : i ∈ replaced s connected) : (s.anims[i]?).any (·.replace == 0) = true :=
  (List.mem_filter.mp h).2

/-- The values to write for `commitStyles()` of animation `i` (§6.4.9): the result of its
target's effect stack with the animations above it left out and with the animation in it
(also when it was removed), for the longhands of its own effect. -/
def commitValues (s : State) (ac : Access) (i : Nat) : List (String × String) :=
  match s.anims[i]? with
  | none => []
  | some a =>
    match s.effectOf a with
    | none => []
    | some e =>
      match e.target with
      | none => []
      | some t =>
        let key := orderKey a
        let anims := (List.range s.anims.size).foldl (fun (arr : Array AnimRec) j =>
          arr.modify j fun b =>
            if j == i then { b with replace := 0 }
            else if !orderLE (orderKey b) key then { b with dead := true }
            else b) s.anims
        let props := targetLonghands e
        (overridesWhere { s with anims } ac (· == t)).filterMap fun o =>
          if props.contains o.property || (Effect.properties e.keyframes).contains o.property
          then some (o.property, o.value) else none

/-- The effect stack of every element (`overridesWhere`). -/
def overrides (s : State) (ac : Access) : List Override := overridesWhere s ac fun _ => true

/-- The state with the animated values of this style change noted (`lastAnimated`). -/
def noteAnimated (s : State) (ovs : List Override) : State :=
  { s with lastAnimated := ovs.filterMap fun o => if o.transition then none else some (o.node, o.property) }

/-- A style change (CSS Transitions 1 §3 "style change event"): the `@keyframes` rules of
the sheets as they are now, then the CSS animations and the transitions of every element
that declares one or owns one. The answer is the state after it. -/
def styleChange (s : State) (ac : Access) : State := Id.run do
  let owners := s.liveCss.filterMap fun i => (s.anims[i]?).bind fun a => if a.dead then none else a.owner
  let elements := (ac.candidates ++ owners).eraseDups
  if elements.isEmpty then return s
  let mut s := withSheet s (ac.sheet ())
  -- (the longhands script animations give a value now: they start no transition)
  let scripted := scriptAnimated s
  for e in elements do
    s := updateAnimations s ac e
    s := updateTransitions s ac e (scripted.getD e [])
  -- every element's before-change style is now this style
  return { s with ended := {} }

/-- A style change in which only the styles of the elements that `keep` holds of can
have changed, and the sheets are as they were: the CSS animations and the transitions of
`elements` (those of them that declare one now) and of the owners of live ones among the
kept. The other elements' animations stay as they are: their declarations and their
before-change and after-change styles are the same. -/
def styleChangeOn (s : State) (ac : Access) (keep : Nat → Bool) (elements : List Nat) : State :=
  let owners := s.liveCss.filterMap fun i =>
    (s.anims[i]?).bind fun a => if a.dead then none else a.owner.bind fun o => if keep o then some o else none
  let changed := (elements ++ owners).eraseDups
  if changed.isEmpty then s else
  let scripted := scriptAnimated s
  let s := changed.foldl (fun s e => updateTransitions (updateAnimations s ac e) ac e (scripted.getD e [])) s
  { s with ended := changed.foldl (fun m e => m.erase e) s.ended }

/-- Kind: correctness (the empty case). Says: a style change that names no element and
finds no live CSS animation or transition leaves the state as it is. Does not say: that a
style change of some elements equals the whole style change when only those elements
changed (tested below, not proved). -/
theorem styleChangeOn_none (s : State) (ac : Access) (keep : Nat → Bool) (h : s.liveCss = []) :
    styleChangeOn s ac keep [] = s := by
  simp [styleChangeOn, h]

/-- The callback number of the animation frame the engine asks for (the page's script
objects answer it with op 67). -/
def frameHandle : Nat := 0x7FFFFFF2

/-- The events of one CSS animation or transition since they were last looked for (CSS
Animations 2 §4.1, CSS Transitions 2 §6.1: the tables of "previous phase" and "current
phase"), with the record of the phase it has now. The elapsed time of a start is the
interval start, max(min(-delay, active duration), 0); of an end, the interval end; of an
iteration, the time of the iteration boundary; of a cancel, the active time last seen. -/
def phaseEvents (s : State) (a : AnimRec) : AnimRec × List CssEvent :=
  match a.owner, s.effectOf a, a.origin with
  | _, _, .script => (a, [])
  | some e, some eff, origin =>
    let ct := a.player.currentTime (s.tl a)
    let back := a.player.rate < 0
    let now : Phase := if a.dead || ct.isNone then .idle else eff.timing.phase ct back
    let iterNow : Int := match eff.timing.currentIteration ct back with
      | some (.fin n) => n
      | _ => a.iteration
    let activeDur : Int := match eff.timing.activeDuration with
      | .fin d => d
      | .inf => 0
    let iterDur : Int := match eff.timing.iterationDuration with
      | .fin d => d
      | .inf => 0
    let startAt : Int := max (min (-eff.timing.delay) activeDur) 0
    let endAt : Int := match eff.timing.endTime with
      | .fin t => max (min (t - eff.timing.delay) activeDur) 0
      | .inf => activeDur
    let activeNow : Int := (eff.timing.activeTime ct back).getD a.activeTime
    let (isAnimation, name) := match origin with
      | .cssAnimation n => (true, n)
      | .cssTransition p => (false, p)
      | .script => (false, "")
    let ev := fun (type : String) (elapsed : Int) => ({ type, target := e, name, elapsed } : CssEvent)
    let evs : List CssEvent :=
      if isAnimation then
        match a.phase, now with
        | .idle, .active | .before, .active => [ev "animationstart" startAt]
        | .idle, .after | .before, .after => [ev "animationstart" startAt, ev "animationend" endAt]
        | .active, .after => [ev "animationend" endAt]
        | .active, .before => [ev "animationend" startAt]
        | .after, .active => [ev "animationstart" endAt]
        | .after, .before => [ev "animationstart" endAt, ev "animationend" startAt]
        | .active, .active =>
          if iterNow != a.iteration then
            [ev "animationiteration" ((if iterNow > a.iteration then iterNow else iterNow + 1) * iterDur)]
          else []
        | .before, .idle | .active, .idle => [ev "animationcancel" a.activeTime]
        | _, _ => []
      else
        match a.phase, now with
        | .idle, .before => [ev "transitionrun" startAt]
        | .idle, .active => [ev "transitionrun" startAt, ev "transitionstart" startAt]
        | .idle, .after => [ev "transitionrun" startAt, ev "transitionstart" startAt, ev "transitionend" endAt]
        | .before, .active => [ev "transitionstart" startAt]
        | .before, .after => [ev "transitionstart" startAt, ev "transitionend" endAt]
        | .active, .after => [ev "transitionend" endAt]
        | .active, .before => [ev "transitionend" startAt]
        | .after, .active => [ev "transitionstart" endAt]
        | .after, .before => [ev "transitionstart" endAt, ev "transitionend" startAt]
        | .before, .idle | .active, .idle => [ev "transitioncancel" a.activeTime]
        | _, _ => []
    ({ a with phase := now, iteration := iterNow, activeTime := activeNow }, evs)
  | _, _, _ => (a, [])

/-- The animation frame's part (HTML "update animations and send events", Web Animations
1 §4.4.18): each pending play or pause task runs at the timeline time, each animation's
finished state is updated, and the events of each CSS animation and transition are
queued (`phaseEvents`). A CSS animation or transition whose element left the document is
cancelled; a transition past its end is retired. -/
def tick (s : State) (connected : Nat → Bool := fun _ => true) : State := Id.run do
  let mut s := s
  for i in [0:s.anims.size] do
    let a := s.anims[i]!
    if a.dead && a.phase == .idle then continue
    if !a.dead && (match a.owner with | some e => !connected e | none => false) then s := kill s i
    let a := s.anims[i]!
    if !a.dead then
      match s.tl a with
      | some t =>
        let eff := s.effEnd a
        let p := if a.player.pending != .none then a.player.ready t eff else a.player
        let p := if p.startTime.isSome then p.updateFinished (some t) eff false false else p
        if p != a.player then s := s.setPlayer i p
      | none => pure ()
    let a := s.anims[i]!
    if a.origin != .script then
      let (a', evs) := phaseEvents s a
      -- a transition past its end is over: retired, with no further event; its end value
      -- is its element's before-change value at the next style change (`State.ended`)
      let over := isCssTransition a'.origin && a'.phase == .after
      let a' := if over then { a' with dead := true, phase := .idle } else a'
      if a' != a || !evs.isEmpty then
        let ended := match over, a'.origin, a'.owner with
          | true, .cssTransition property, some e =>
            s.ended.insert e ((property, a'.toText) :: (s.ended.getD e []).filter (·.1 != property))
          | _, _, _ => s.ended
        s := { s with anims := s.anims.set! i a', events := s.events ++ evs.toArray, ended,
                      liveCss := if a'.dead then s.liveCss.erase i else s.liveCss }
  -- §5.5: after the timelines are updated and before the events are sent
  return removeReplaced s connected

/-- Whether the page needs another animation frame for its animations: an event waits, an
animation is pending or running, a CSS animation or transition has events not yet
looked for, or an animation has acts that no script object took yet (a promise to
resolve or reject: a style change that cancels an animation in the task that made it
leaves its `finished` promise to reject, and only a frame delivers that). -/
def needsFrame (s : State) : Bool :=
  !s.events.isEmpty || s.anims.any fun a =>
    if !a.player.out.isEmpty then true
    else if a.dead then a.phase != .idle
    else
      let tl := s.tl a
      tl.isSome && (a.player.pending != .none || a.player.playState tl (s.effEnd a) == .running
        || (a.origin != .script && a.phase == .idle && (a.player.currentTime tl).isSome))

/-- Kind: liveness (a promise is not left waiting). Says: while an animation of the page
holds acts that no script object took, the page needs a frame, whatever the animation's
state (dead, idle, never ticked). Does not say: that the frame comes (the host asks for
it after each measure and each frame: `Hosts.Page`), or that a script object exists to
take the acts (the frame's part takes and drops them when none does). -/
theorem needsFrame_out (s : State) (a : AnimRec) (h : a ∈ s.anims) (ho : a.player.out.isEmpty = false) :
    needsFrame s = true := by
  simp only [needsFrame, Bool.or_eq_true]
  right
  exact Array.any_eq_true'.mpr ⟨a, h, by simp [ho]⟩


/-! ## The compositor snapshot

On a page whose animations are all CSS animations and transitions of `transform` and
`opacity`, and whose scripts can not observe an animation frame (`compositorEligible`),
the animated values are a function of the timeline time alone until the next script
turn. `Compositor.snapshot` takes, once, everything of `overridesWhere` that does not
depend on the time: the animations in composite order, each animated property's
keyframes with their computed values (`Effect.propertyKeyframes`, with the same
`compute` and `withCurrentColor`), the underlying value, the timing and the player.
`Compositor.overridesAt` then gives the effect stacks at any time with no CSS parse and
no call to the page. The render uses it in place of a script turn for each frame
(`WebDocument`, request field `timelineMs`). Record:
docs/designissues/2026-12-03-css-compositor.md. -/

namespace Compositor

/-- One animated property of one animation. -/
structure PropPart where
  property : String
  kind : Value.Kind
  /-- The computed style without animations; none for a property the engine does not
  compute (not animated). -/
  base : Option Value
  /-- The keyframes with their computed values, made when a value of the part is first needed
  (`stackAt` at a time when the effect gives a value). A rest value needs only `base`: before
  the thunk, a part before its start computed every keyframe of its properties (on the ident page
  at the first layout of the story, 158 animations, 552 keyframe values, 363 M instructions of a
  564 M render call; frame budget `ident-sound-layout instructionsLayoutRender`). -/
  pks : Thunk (List Effect.PK)
  deriving Inhabited

/-- From which timeline time the progress of a part's effect stops changing, and that progress:
`never` (it may change at any time), `always p` (a held player, or one with no timeline: the
progress does not depend on the time), `after t p` (a forwards run at rate 1 past its end:
`p` at every time from `t` on, by `Timing.progress_after_end`). -/
inductive Settle where
  | never
  | always (p : Option Int)
  | after (t : Int) (p : Option Int)
  deriving Inhabited, Repr

/-- The progress that a `Settle` gives at timeline time `now`, when it gives one. -/
def Settle.at : Settle → Int → Option (Option Int)
  | .never, _ => none
  | .always p, _ => some p
  | .after t p, now => if t ≤ now then some p else none

/-- The `Settle` of an effect's timing under a player. -/
def settleOf (timing : Timing) (player : Player) (timeline : Bool) : Settle :=
  if !timeline then .always (timing.progress (player.currentTime none) (player.rate < 0))
  else match player.holdTime with
    | some h => .always (timing.progress (some h) (player.rate < 0))
    | none =>
      match player.startTime, timing.endTime with
      | some st, .fin e =>
        if player.rate == one && 0 ≤ timing.endDelay then .after (st + e) (timing.progress (some e) false)
        else .never
      | _, _ => .never

/-- The hold time of `a` is one that `Player.updateFinished` sets at the end of a forwards run at
rate 1 on the timeline: an end time `e` of the effect with an end delay of 0 or more, a hold time
at or after `e`, a start time, and no task and no rate change pending. With such a hold the effect
gives at every later time the values that it gives at `e` (`Timing.progress_after_end`), as it
does with no hold from the start time; and a `tick` at a time before the end takes the hold away
again (`updateFinished` with no seek works from the start time). -/
def endHeld (s : State) (a : AnimRec) : Bool :=
  match a.player.holdTime, a.player.startTime, s.effectOf a with
  | some h, some _, some eff =>
    a.timeline && a.player.rate == one && a.player.pending == .none && a.player.pendingRate.isNone &&
      decide (0 ≤ eff.timing.endDelay) &&
      (match eff.timing.endTime with
       | .fin e => decide (e ≤ h)
       | .inf => false)
  | _, _, _ => false

/-- The player as the compositor reads it: with an end hold (`endHeld`) taken away, so that the end
of a CSS animation with `fill: forwards` or `both` changes neither `key` nor the snapshot
(section A5 of docs/designissues/2026-12-03-css-compositor.md). -/
def keyPlayer (s : State) (a : AnimRec) : Player :=
  if endHeld s a then { a.player with holdTime := none } else a.player

/-- One animation of the effect stacks, in composite order. -/
structure Part where
  node : Nat
  timing : Timing
  player : Player
  timeline : Bool
  transition : Bool
  /-- The effect has a property that the engine animates (`animatable`). -/
  animates : Bool
  /-- Each animated property's keyframes with their computed values. Made when a time first
  needs them (`valuesAt` at a time when the effect gives a value), as `overridesWhere` reads
  the keyframes only of an effect with a progress: a snapshot of a page whose animations
  have mostly ended or not started costs no more to make than one `overridesWhere`. -/
  props : Thunk (List PropPart)
  /-- From when the progress stops changing (`settleOf`), made once with the part: a part past
  its end costs no `Timing.progress` call in a frame (`Part.progressAt_settled`). -/
  settle : Settle := settleOf timing player timeline
  settle_eq : settle = settleOf timing player timeline := by rfl

instance : Inhabited Part where
  default :=
    { node := 0, timing := default, player := default, timeline := true, transition := false,
      animates := false, props := Thunk.pure [] }

structure Snapshot where
  parts : List Part := []
  deriving Inhabited

/-- What `overridesWhere s ac keep` reads of `s` and `ac` that does not depend on the
timeline time. A player held at the end of its run (`endHeld`) is taken with no hold
(`keyPlayer`): its values at every time from the end on are those of the hold. -/
def snapshot (s : State) (ac : Access) (keep : Nat → Bool := fun _ => true) : Snapshot :=
  { parts := (ordered s (fun t => ac.connected t && keep t)).filterMap fun (_, a) => do
      let eff ← s.effectOf a
      let e ← eff.target
      let names := Effect.properties eff.keyframes
      let props := Thunk.mk fun _ => names.filterMap fun property =>
        if !animatable property then none else
        let compute := fun (text : String) =>
          (ac.compute e property text).map fun t => withCurrentColor ac e property (Value.parse t)
        some { property, kind := kindOf property,
               base := (ac.base e property).map fun t => withCurrentColor ac e property (Value.parse t),
               pks := Thunk.mk fun _ => Effect.propertyKeyframes eff.keyframes eff.composite property compute eff.neutralEasing }
      pure { node := e, timing := eff.timing, player := keyPlayer s a, timeline := a.timeline,
             transition := isCssTransition a.origin, animates := names.any animatable, props } }

/-- The progress of a part's effect at timeline time `now` (`State.progressOf`). -/
def Part.progressAt (pt : Part) (now : Int) : Option Int :=
  pt.timing.progress (pt.player.currentTime (if pt.timeline then some now else none)) (pt.player.rate < 0)

theorem one_pos : (0 : Int) < one := by decide

/-- Kind: property (a cost change that keeps the values). Says: where a part's `Settle` gives a
progress at timeline time `now`, it is the progress `progressAt` computes there. Does not say:
that the part's player is that of the page (`snapshot` takes `keyPlayer`; the key decides). -/
theorem Part.progressAt_settled (pt : Part) (now : Int) (p : Option Int) (h : pt.settle.at now = some p) :
    pt.progressAt now = p := by
  rw [pt.settle_eq] at h
  unfold settleOf at h
  unfold Part.progressAt
  cases ht : pt.timeline
  · simp only [ht, Bool.not_false, if_true, Settle.at, Option.some.injEq] at h
    simpa using h
  · simp only [ht, Bool.not_true, Bool.false_eq_true, if_false, if_true] at h ⊢
    cases hh : pt.player.holdTime with
    | some hv =>
      simp only [hh, Settle.at, Option.some.injEq] at h
      simp only [Player.currentTime, hh]
      exact h
    | none =>
      simp only [hh] at h
      cases hs : pt.player.startTime with
      | none => simp [hs, Settle.at] at h
      | some st =>
        cases he : pt.timing.endTime with
        | inf => simp [hs, he, Settle.at] at h
        | fin e =>
          simp only [hs, he] at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨hr, hd⟩ := hc
            simp only [Settle.at] at h
            split at h
            · rename_i hle
              simp only [Option.some.injEq] at h
              subst h
              simp only [Player.currentTime, hh, hs, hr, Fix.mul_one]
              exact Timing.progress_after_end _ e (now - st) he hd (by omega)
            · simp at h
          · simp [Settle.at] at h

/-- The progress of a part at timeline time `now`: its `Settle` when that gives one, otherwise
`progressAt` (the same value: `Part.progressAt_settled`). -/
@[inline] def Part.progressNow (pt : Part) (now : Int) : Option Int :=
  match pt.settle.at now with
  | some p => p
  | none => pt.progressAt now

/-- Kind: property. Says: `progressNow` is `progressAt`. Does not say: what either costs. -/
theorem Part.progressNow_eq (pt : Part) (now : Int) : pt.progressNow now = pt.progressAt now := by
  unfold Part.progressNow
  split
  · rename_i p h
    exact (Part.progressAt_settled pt now p h).symm
  · rfl

/-- The part is before the start of its active interval at timeline time `now`: a part on the
timeline at rate 1 whose current time (`Player.currentTime`: its hold time when it has one, else
from its start time) is below its delay. A part whose play task waits has the hold time 0 and no
start time (`Player.play`). Says: only that; a part for which it holds and that gives no value
(`progressNow` none) has a delay and no backwards fill.

Until 2026-12-04 it asked for a start time and no hold. A part whose play task waited then had no
rest value, and had one from the frame that resolved the task: the render laid the page out in
that frame (`valueStart:transform`; on the ident page the frames after the story started,
`tools/ios/test_turn_full.py` ticks 4 and 8). -/
def Part.beforeStart (pt : Part) (now : Int) : Bool :=
  pt.timeline && pt.player.rate == one &&
    (match pt.player.currentTime (some now) with
     | some ct => decide (ct < pt.timing.delay)
     | none => false)

/-- The effect stacks at timeline time `now`: for each element and property, in the order
`overridesWhere` lists them, the top value (a `Value`, not text), whether a transition gives it,
and whether it is a rest value. With `rests` false there is no rest value. With `rests` true, a
part past the end of its run that gives no value now (`fill: none` or `backwards`, a `Settle`
`after` that has started), or a part before its start that gives no value now (a delay with
`fill: none` or `forwards`, `Part.beforeStart`), puts the underlying value of each of its
properties at its place in the order, where no part gives a value: the render can then paint the
start and the end of such an animation on the kept layout, as a value of a paint slot, when that
value is a slot value (`WebDocument.compositedFrame`). Until 2026-12-03 only the end had a rest
value, and the first frame of each animation with a delay and no backwards fill laid the page out
(14 layouts in 42 s of the ident page, `valueStart:transform`; issue
https://github.com/danbri/factoidal-core/issues/1391). A part past its end costs no
`Timing.progress` call (`Part.progressNow`). -/
def stackAt (snap : Snapshot) (now : Int) (rests : Bool := false) :
    List (Nat × String × Value × Bool × Bool) := Id.run do
  let mut stack : Std.HashMap (Nat × String) (Value × Bool × Bool) := {}
  let mut keys : Array (Nat × String) := #[]
  for pt in snap.parts do
    let e := pt.node
    let some p := pt.progressNow now
      | if rests && pt.animates && ((match pt.settle with | .after t _ => t ≤ now | _ => false) ||
            pt.beforeStart now) then
          for pr in pt.props.get do
            if !stack.contains (e, pr.property) then
              let some b := pr.base | continue
              keys := keys.push (e, pr.property)
              stack := stack.insert (e, pr.property) (b, pt.transition, true)
        continue
    for pr in pt.props.get do
      let underlying : Value ← match stack[(e, pr.property)]? with
        | some (v, _) => pure v
        | none =>
          let some b := pr.base | continue
          pure b
      match Effect.valueOfPks pr.pks.get pr.kind p underlying with
      | some v =>
        if !stack.contains (e, pr.property) then keys := keys.push (e, pr.property)
        stack := stack.insert (e, pr.property) (v, pt.transition, false)
      | none => pure ()
  return keys.toList.filterMap fun k => (stack[k]?).map fun (v, t, r) => (k.1, k.2, v, t, r)

/-- The values of the effect stacks at timeline time `now`: for each element and property,
in the order `overridesWhere` lists them, the top value (a `Value`, not text) and whether a
transition gives it (`stackAt` with no rest value). -/
def valuesAt (snap : Snapshot) (now : Int) : List (Nat × String × Value × Bool) :=
  (stackAt snap now).map fun (n, p, v, t, _) => (n, p, v, t)

/-- The effect stacks at timeline time `now`, as `overridesWhere` gives them at a state
whose time is `now` (checked by the tests below and by the frame replay; not proved). -/
def overridesAt (snap : Snapshot) (now : Int) : List Override :=
  (valuesAt snap now).map fun (node, property, v, transition) =>
    { node, property, transition, value := overrideText property v }

/-- What `snapshot` reads of one animation that a frame (`tick`) or a script can change:
the start time, hold time and rate of `keyPlayer` (`Player.currentTime`), whether the
animation is removed, and its replace state. -/
def keyOf (s : State) (a : AnimRec) : Option Int × Option Int × Int × Bool × Nat :=
  let p := keyPlayer s a
  (p.startTime, p.holdTime, p.rate, a.dead, a.replace)

/-- Kind: property (what the key reads). Says: two animations of states with the same effects
have the same `keyOf` when they have the same effect, timeline flag, start time, hold time, rate,
pending task, pending rate, removal and replace state. Does not say: anything of the rest of a
player (acts, promises, the previous current time). -/
theorem keyOf_congr (s s' : State) (a a' : AnimRec) (he : s.effects = s'.effects)
    (h1 : a.effect = a'.effect) (h2 : a.timeline = a'.timeline)
    (h3 : a.player.startTime = a'.player.startTime) (h4 : a.player.holdTime = a'.player.holdTime)
    (h5 : a.player.rate = a'.player.rate) (h6 : a.player.pending = a'.player.pending)
    (h7 : a.player.pendingRate = a'.player.pendingRate) (h8 : a.dead = a'.dead) (h9 : a.replace = a'.replace) :
    keyOf s a = keyOf s' a' := by
  have hh : endHeld s a = endHeld s' a' := by
    simp only [endHeld, State.effectOf, he, h1, h2, h3, h4, h5, h6, h7]
  unfold keyOf keyPlayer
  rw [hh]
  split <;> simp [h3, h4, h5, h8, h9]

/-- What `snapshot` reads of each animation that a frame (`tick`) or a script can change
(`keyOf`). Two states with the same `now`, the same effects, the same `key` and the same
`Access` give snapshots with the same values (`Part.progressAt`) at every time from `now`
on. The rest of a player (the previous current time, the pending tasks, the acts) changes
in frames and is not read. A hold that `tick` sets at the end of a forwards run at rate 1 is
not in the key (`keyPlayer`): until 2026-12-03 each such end changed the key, and on the
ident page each end made a layout (section A5 of docs/designissues/2026-12-03-css-compositor.md). -/
def key (s : State) : Array (Option Int × Option Int × Int × Bool × Nat) :=
  s.anims.map (keyOf s)

/-- A part's values change after timeline time `now`: it animates a property, its player
runs on the timeline (no hold time, a start time, a rate that is not 0), and its effect is
in the active phase, or before it while the rate is above 0, or after it while the rate is
below 0 (Web Animations 1 §4.6.5, the phase in the direction of play). Otherwise (held,
idle, or past the active phase) the part gives the same values at every later time while
its player stays as in the snapshot. -/
def Part.movingRef (pt : Part) (now : Int) : Bool :=
  if !pt.animates || !pt.timeline || pt.player.holdTime.isSome || pt.player.startTime.isNone ||
      pt.player.rate == 0 then false
  else match pt.timing.phase (pt.player.currentTime (some now)) (pt.player.rate < 0) with
    | .active => true
    | .before => pt.player.rate > 0
    | .after => pt.player.rate < 0
    | .idle => false

/-- `movingRef` with no phase computed for a part whose `Settle` gives its progress at `now`
(the same answer: `Part.moving_eq`). -/
def Part.moving (pt : Part) (now : Int) : Bool :=
  if (pt.settle.at now).isSome then false else pt.movingRef now

/-- Kind: property (a cost change that keeps the answer). Says: `moving` is `movingRef`: a part
whose `Settle` gives its progress at `now` does not move. Does not say: anything of a part that
it does not settle. -/
theorem Part.moving_eq (pt : Part) (now : Int) : pt.moving now = pt.movingRef now := by
  unfold Part.moving
  cases hs : pt.settle.at now with
  | none => rfl
  | some p =>
    simp only [Option.isSome_some, if_true]
    have h := hs
    rw [pt.settle_eq] at h
    unfold settleOf at h
    unfold Part.movingRef
    cases ht : pt.timeline
    · simp
    · simp only [ht, Bool.not_true, Bool.false_eq_true, if_false] at h
      cases hh : pt.player.holdTime with
      | some hv => simp
      | none =>
        simp only [hh] at h
        cases hst : pt.player.startTime with
        | none => simp
        | some st =>
          cases he : pt.timing.endTime with
          | inf => simp [hst, he, Settle.at] at h
          | fin e =>
            simp only [hst, he] at h
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              obtain ⟨hr, hd⟩ := hc
              simp only [Settle.at] at h
              split at h
              · rename_i hle
                have h1 : decide (one < 0) = false := by decide
                have hph : pt.timing.phase (some (now - st)) false = .after :=
                  Timing.phase_after_end _ e (now - st) he hd (by omega)
                simp [Player.currentTime, hh, hst, hr, Fix.mul_one, h1, hph]
              · simp at h
            · simp [Settle.at] at h

/-- The motion of the values after timeline time `now`: whether a part is `moving`, and,
when every moving part is before its active phase with a rate of 1 (CSS animations and
transitions), the first timeline time at which one of them starts (its start time plus the
before-active boundary); the values stay as at `now` until then. None when a moving part is
active (its values change at every time) or nothing moves. -/
def motion (snap : Snapshot) (now : Int) : Bool × Option Int := Id.run do
  let mut moving := false
  let mut next : Option Int := none
  let mut every := false
  for pt in snap.parts do
    if pt.moving now then
      moving := true
      match pt.player.startTime with
      | some s =>
        if pt.player.rate == Fix.one &&
            pt.timing.phase (pt.player.currentTime (some now)) false == .before then
          let t := s + pt.timing.beforeActive
          next := some (match next with | some n => min n t | none => t)
        else every := true
      | none => every := true
  return (moving, if every then none else next)

/-! ### Still windows (stage S1 of section 9.28 of
docs/designissues/2026-12-03-bubblepopview-frame-path.md; issue
https://github.com/danbri/factoidal-core/issues/1389)

A host that knows that the values cannot change before a time does not call the render before
it. `stackStill` gives that time with the stacks, from the keyframes: between two keyframes with
equal values, and within one step of a `steps(...)` easing, the value of a property does not
change. -/

/-- The keyframe interval that `Effect.valueOfPks` takes at an iteration progress in [0, 1), and
the step of its easing there (`Easing.stepOf`; none for an easing that is not `steps`). -/
structure Piece where
  lo : Int
  hi : Int
  step : Option Int
  deriving BEq, Repr, Inhabited

/-- The two keyframes of the interval of `pks` at progress `p` (`Effect.interval`, as
`Effect.valueOfPks` takes it) with its `Piece`. None for `p` outside [0, 1) or an interval of
length 0 or less. -/
def pieceOf (pks : List Effect.PK) (p : Int) : Option (Effect.PK × Effect.PK × Piece) :=
  if decide (p < 0) || decide (Fix.one ≤ p) then none else
  match Effect.interval p pks with
  | none => none
  | some (a, b) =>
    let w := b.offset - a.offset
    if decide (w ≤ 0) || decide (p < a.offset) then none else
    let step := match a.easing with
      | .steps n pos => some (Easing.stepOf n pos ((Fix.div (p - a.offset) w).getD 0) false)
      | _ => none
    some (a, b, { lo := a.offset, hi := b.offset, step })

/-- The piece of one property at progress `p` over `underlying`, and the progress before which
each progress from `p` on gives the value at `p`. Two cases: an interval whose two resolved
keyframe values are equal (`Value.interpolate` gives the first one at every progress when they
are equal), to the end of the interval; an interval with a `steps(...)` easing, to its next step
(the value depends on the progress through the step only). None otherwise: the value changes at
`p`. A progress of the same `Piece` (`pieceOf`) gives the same value, over the same underlying
value. -/
def pieceEnd (pks : List Effect.PK) (kind : Value.Kind) (p : Int) (underlying : Value) :
    Option (Piece × Int) :=
  match pieceOf pks p with
  | none => none
  | some (a, b, pc) =>
    match a.easing with
    | .steps n pos =>
      if n == 0 || decide (Easing.jumps n pos ≤ 0) then none else
      let w := b.offset - a.offset
      let d := (Fix.div (p - a.offset) w).getD 0
      let k := d * (n : Int) / Fix.scale
      -- the distance at which `d · n` reaches the next whole number, and its progress (both up)
      let dn := ((k + 1) * Fix.scale + (n : Int) - 1) / (n : Int)
      some (pc, min b.offset (a.offset + (dn * w + Fix.scale - 1) / Fix.scale))
    | _ =>
      if Effect.resolved kind underlying a == Effect.resolved kind underlying b then some (pc, b.offset)
      else none

/-- The iteration (a whole number) of a part on the timeline with a start time and a finite
iteration duration above 0, at timeline time `t`, as the overall progress gives it at rate 1. -/
def Part.iterationAt (pt : Part) (t : Int) : Option Int :=
  match pt.player.startTime, pt.timing.iterationDuration with
  | some st, .fin d =>
    if decide (d ≤ 0) then none else
    (Fix.div (t - st - pt.timing.delay) d).map fun q => (q + pt.timing.iterationStart) / Fix.scale
  | _, _ => none

/-- For a part in its active phase at `now`, on the timeline at rate 1 with no hold, a start
time, effect easing `linear`, direction `normal` and a finite iteration duration above 0, whose
iteration progress at `now` is `p`: its iteration, and the timeline time (rounded down) at which
its iteration progress reaches `pe` in that iteration, at most the end of its active phase.
None for any other part. -/
def Part.reachAt (pt : Part) (now p pe : Int) : Option (Int × Int) :=
  if !pt.timeline || pt.player.holdTime.isSome || pt.player.rate != Fix.one ||
      pt.timing.easing != .linear || pt.timing.direction != .normal then none else
  match pt.player.startTime, pt.timing.iterationDuration with
  | some st, .fin d =>
    if decide (d ≤ 0) || pt.timing.phase (some (now - st)) false != .active then none else
    match Fix.div (now - st - pt.timing.delay) d with
    | none => none
    | some q =>
      let o := q + pt.timing.iterationStart
      if decide (o < 0) || o % Fix.scale != p then none else
      let i := o / Fix.scale
      let t := st + pt.timing.delay + ((i * Fix.scale + pe - pt.timing.iterationStart) * d) / Fix.scale
      some (i, match pt.timing.activeAfter with
        | .fin aa => min t (st + aa)
        | .inf => t)
  | _, _ => none

/-- `stackAt snap now rests`, with `motion snap now`, and a still bound: a whole ms of the
timeline after `now` before which every whole ms gives the stacks of `now`, or none (no claim).

The bound is the least, over the parts, of: for a moving part before its start at rate 1, its
start (as `motion`); for a moving part in its active phase (`Part.reachAt`), the time at which its
progress leaves the piece of one of its properties (`pieceEnd`). A part that does not move
(`Part.moving` false) gives the same values at every later time and no bound. Any other moving
part (in motion at `now`, or a timing that `reachAt` does not take) makes no claim.

Check before the bound is given: at its last whole ms, each part with a piece has the same
iteration, is active, and has the same piece of each property. In one iteration at rate 1 with
linear effect easing the progress does not go down as the time goes up (`Fix.div` by one
positive duration), so every whole ms of the window has the pieces of `now`; the parts below a
part in each stack then give the same underlying values. A window shorter than 2 ms gives none.
The stacks and the motion are those of `stackAt` and `motion` (the guards below). -/
def stackStill (snap : Snapshot) (now : Int) (rests : Bool := false) :
    List (Nat × String × Value × Bool × Bool) × (Bool × Option Int) × Option Int := Id.run do
  let mut stack : Std.HashMap (Nat × String) (Value × Bool × Bool) := {}
  let mut keys : Array (Nat × String) := #[]
  let mut moving := false
  let mut next : Option Int := none
  let mut every := false
  let mut claim := true
  let mut bound : Option Int := none
  let mut checks : Array (Part × Int × List (List Effect.PK × Piece)) := #[]
  for pt in snap.parts do
    let e := pt.node
    let mv := pt.moving now
    let mut starts : Option Int := none
    if mv then
      moving := true
      match pt.player.startTime with
      | some s =>
        if pt.player.rate == Fix.one &&
            pt.timing.phase (pt.player.currentTime (some now)) false == .before then
          let t := s + pt.timing.beforeActive
          starts := some t
          next := some (match next with | some n => min n t | none => t)
          bound := some (match bound with | some b => min b t | none => t)
        else every := true
      | none => every := true
    -- a moving part that is not before its start: its pieces decide
    let active := claim && mv && starts.isNone
    let some p := pt.progressNow now
      | if active then claim := false
        if rests && pt.animates && ((match pt.settle with | .after t _ => t ≤ now | _ => false) ||
            pt.beforeStart now) then
          for pr in pt.props.get do
            if !stack.contains (e, pr.property) then
              let some b := pr.base | continue
              keys := keys.push (e, pr.property)
              stack := stack.insert (e, pr.property) (b, pt.transition, true)
        continue
    let mut ok := active
    let mut pe : Int := Fix.one
    let mut pieces : List (List Effect.PK × Piece) := []
    for pr in pt.props.get do
      let underlying : Value ← match stack[(e, pr.property)]? with
        | some (v, _) => pure v
        | none =>
          let some b := pr.base | continue
          pure b
      if ok then
        match pieceEnd pr.pks.get pr.kind p underlying with
        | some (pc, en) =>
          pieces := (pr.pks.get, pc) :: pieces
          pe := min pe en
        | none => ok := false
      match Effect.valueOfPks pr.pks.get pr.kind p underlying with
      | some v =>
        if !stack.contains (e, pr.property) then keys := keys.push (e, pr.property)
        stack := stack.insert (e, pr.property) (v, pt.transition, false)
      | none => pure ()
    if active then
      if ok then
        match pt.reachAt now p pe with
        | some (i, t) =>
          bound := some (match bound with | some b => min b t | none => t)
          checks := checks.push (pt, i, pieces)
        | none => claim := false
      else claim := false
  let out := keys.toList.filterMap fun k => (stack[k]?).map fun (v, t, r) => (k.1, k.2, v, t, r)
  let still : Option Int :=
    if !claim then none else
    match bound with
    | none => none
    | some t =>
      let u := t / Fix.scale
      if decide (u ≤ now / Fix.scale + 1) then none else
      let last := Fix.ofInt (u - 1)
      let same := checks.all fun (pt, i, pieces) =>
        match pt.player.startTime, pt.iterationAt last, pt.progressAt last with
        | some st, some i', some p' =>
          i' == i && pt.timing.phase (some (last - st)) false == .active &&
            pieces.all fun (pks, pc) => (pieceOf pks p').map (·.2.2) == some pc
        | _, _, _ => false
      if same then some u else none
  return (out, (moving, if every then none else next), still)

end Compositor

/-- The properties a compositor frame may animate: those painted with no layout of the
other elements. -/
def compositorProperties : List String := ["transform", "opacity"]

/-- Kind: definition (a policy, not a theorem).
Says: true when every animation of the page is a CSS animation or a CSS transition (none
made by a script), none waits for a play or pause task, none holds acts for a script
object (a promise to settle), every live one has had its events looked for, no event
waits for the page, every animatable property they animate is `transform` or `opacity`,
and `listens` (a script listens for an animation or transition event) is false. Then a
frame changes nothing that a script can observe without a turn of its own, and the
render may compute the animated values from the time (`Compositor.overridesAt`) with no
script turn.
Does not say: that the page's scripts never read an animated value (a layout read in a
script turn still gets them, from the measure); that the composited values equal those a
turn would give (checked by test, not proved); anything of SVG animation elements or of
script `requestAnimationFrame` (the page's own frames are asked for as before). -/
def compositorEligible (s : State) (listens : Bool) : Bool :=
  !listens && s.events.isEmpty && s.anims.all fun a =>
    a.player.out.isEmpty &&
    (if a.dead then a.phase == .idle
     else
      a.origin != .script && a.player.pending == .none &&
      !(a.phase == .idle && (a.player.currentTime (s.tl a)).isSome) &&
      (match a.origin with
        | .cssTransition p => !animatable p || compositorProperties.contains p
        | _ => true) &&
      (match s.effectOf a with
        | some eff => (Effect.properties eff.keyframes).all fun p => !animatable p || compositorProperties.contains p
        | none => true))

/-- Kind: property. Says: a page with a script that listens for animation events is
never composited. Does not say: anything of a page with no such listener. -/
theorem compositorEligible_listens (s : State) : compositorEligible s true = false := by
  simp [compositorEligible]

/-- Whether the page needs an animation frame for its animations when the render can
composite them: as `needsFrame`, except that an eligible page needs none. -/
def wantsFrame (s : State) (listens : Bool) : Bool :=
  needsFrame s && !compositorEligible s listens

/-- Kind: property (behaviour unchanged where the compositor does not apply). Says: on a
page that is not eligible, `wantsFrame` is `needsFrame`. -/
theorem wantsFrame_not_eligible (s : State) (listens : Bool) (h : compositorEligible s listens = false) :
    wantsFrame s listens = needsFrame s := by
  simp [wantsFrame, h]

/-! ## Tests: the three paths of css/support/interpolation-testcommon.js -/

private def acOf (styles : List (Nat × List (String × String))) (decls : List (Nat × List (String × String)))
    (sheet : String) (prev : List (Nat × List (String × String)) := []) : Access :=
  { connected := fun _ => true
    base := fun e p => ((styles.lookup e).getD []).lookup p
    prev := fun e p => ((prev.lookup e).getD []).lookup p
    changed := fun e => ((styles.lookup e).getD []).filterMap fun (k, v) =>
      if ((prev.lookup e).getD []).lookup k != some v then some k else none
    compute := fun _ _ text => some text
    decls := fun e => (decls.lookup e).getD []
    candidates := decls.map (·.1)
    sheet := fun _ => sheet }

-- CSS Animations: @keyframes with a delay of minus half the duration
private def acA : Access := acOf [(5, [("width", "50px")])]
  [(5, [("animation-name", "a1"), ("animation-duration", "100s"), ("animation-delay", "-50s"),
        ("animation-timing-function", "cubic-bezier(0, 0.23333333333333334, 1, 0.23333333333333334)")])]
  "@keyframes a1 {from {width:10px;}to {width:20px;}}"
#guard overrides (styleChange {} acA) acA == [{ node := 5, property := "width", value := "13px" }]
-- the same animation at a later style change is the same animation
#guard (styleChange (styleChange {} acA) acA).anims.size == 1
-- the name leaves: cancelled
#guard overrides (styleChange (styleChange {} acA) (acOf [(5, [("width", "50px")])] [] "")) (acOf [(5, [("width", "50px")])] [] "") == []
-- a style change of one element (`styleChangeOn`) and its effect stack (`overridesWhere`):
-- two elements with the animation; element 6 alone is looked at again, element 5 keeps
-- the values it had, and the two parts are the whole answer
private def acTwo : Access := acOf [(5, [("width", "50px")]), (6, [("width", "70px")])]
  [(5, [("animation-name", "a1"), ("animation-duration", "100s"), ("animation-delay", "-50s"), ("animation-timing-function", "linear")]),
   (6, [("animation-name", "a1"), ("animation-duration", "100s"), ("animation-delay", "-50s"), ("animation-timing-function", "linear")])]
  "@keyframes a1 {from {width:10px;}to {width:20px;}}"
private def acOne : Access := { acTwo with decls := fun e => if e == 6 then [] else acTwo.decls e, candidates := [5] }
private def sTwo : State := styleChange {} acTwo
#guard (overrides sTwo acTwo).length == 2
#guard overridesWhere sTwo acTwo (· == 6) == (overrides sTwo acTwo).filter (·.node == 6)
#guard (overrides sTwo acTwo).filter (·.node != 6) ++ overridesWhere sTwo acTwo (· == 6) == overrides sTwo acTwo
-- element 6 no longer names the animation: the style change of element 6 alone cancels
-- it, as the whole style change does
#guard overrides (styleChangeOn sTwo acOne (· == 6) []) acOne == overrides (styleChange sTwo acOne) acOne
#guard overrides (styleChangeOn sTwo acOne (· == 6) []) acOne == [{ node := 5, property := "width", value := "15px" }]
-- a style change of no element changes nothing
#guard (styleChangeOn sTwo acTwo (fun _ => false) []).anims.size == sTwo.anims.size
-- issue 1400: the state of a page that had no animation and no declaration at its first style
-- change has read no `@keyframes` rule (the host made no style change). A style change of the
-- one element that now names an animation (a `class` or `style` write: the host's partial path,
-- `styleChangeOn`) reads the sheets and starts it, as the whole style change does
private def acLate : Access := acOf [(5, [("width", "50px")])]
  [(5, [("animation-name", "a1"), ("animation-duration", "100s"), ("animation-delay", "-50s"),
        ("animation-timing-function", "linear")])]
  "@keyframes a1 {from {width:10px;}to {width:20px;}}"
#guard ({} : State).rules.isEmpty
#guard (styleChangeOn {} acLate (· == 5) [5]).anims.size == 1
#guard overrides (styleChangeOn {} acLate (· == 5) [5]) acLate == [{ node := 5, property := "width", value := "15px" }]
#guard overrides (styleChangeOn {} acLate (· == 5) [5]) acLate == overrides (styleChange {} acLate) acLate
-- a name that no `@keyframes` rule of the sheets has starts nothing
#guard (styleChangeOn {} (acOf [(5, [("width", "50px")])] [(5, [("animation-name", "none1"), ("animation-duration", "1s")])]
  "@keyframes a1 {to {width:20px;}}") (· == 5) [5]).anims.size == 0

-- a neutral `from` keyframe takes the underlying value and the element's timing function
private def acN : Access := acOf [(5, [("width", "50px")])]
  [(5, [("animation-name", "a1"), ("animation-duration", "100s"), ("animation-delay", "-50s"),
        ("animation-timing-function", "linear")])]
  "@keyframes a1 {to {width:20px;}}"
#guard overrides (styleChange {} acN) acN == [{ node := 5, property := "width", value := "35px" }]

-- CSS Transitions: the value changes between two style changes, with a delay of minus half
private def acT : Access := acOf [(7, [("width", "20px"), ("color", "rgb(0, 0, 0)")])]
  [(7, [("transition-property", "width"), ("transition-duration", "100s"), ("transition-delay", "-50s"),
        ("transition-timing-function", "linear")])]
  "" [(7, [("width", "10px"), ("color", "rgb(0, 0, 0)")])]
#guard overrides (styleChange {} acT) acT == [{ node := 7, property := "width", value := "15px", transition := true }]
-- no change, no transition; a value that does not interpolate starts none
#guard (styleChange {} (acOf [(7, [("width", "20px")])] [(7, [("transition-duration", "100s")])] "" [(7, [("width", "20px")])])).anims.size == 0
#guard (styleChange {} (acOf [(7, [("width", "auto")])] [(7, [("transition-duration", "100s")])] "" [(7, [("width", "20px")])])).anims.size == 0
-- transition-property: all (the initial value) with allow-discrete flips at 50%
private def acD : Access := acOf [(7, [("width", "auto")])]
  [(7, [("transition-duration", "100s"), ("transition-delay", "-50s"), ("transition-behavior", "allow-discrete"),
        ("transition-timing-function", "steps(1, end)")])] "" [(7, [("width", "20px")])]
#guard overrides (styleChange {} acD) acD == [{ node := 7, property := "width", value := "20px", transition := true }]

-- a transition that ran to its end is not started again from its last sampled value: the
-- before-change value of its longhand is its end value (`State.ended`)
private def acRun (before : String) : Access := acOf [(7, [("width", "20px")])]
  [(7, [("transition-property", "width"), ("transition-duration", "1s"), ("transition-timing-function", "linear")])]
  "" [(7, [("width", before)])]
private def sRun : State := tick { tick (styleChange {} (acRun "10px")) with now := Fix.ofInt 2000 }
#guard (styleChange {} (acRun "10px")).liveCss.length == 1
#guard sRun.liveCss == [] && sRun.ended.getD 7 [] == [("width", "20px")]
#guard (styleChange sRun (acRun "19.9px")).anims.size == 1 && (styleChange sRun (acRun "19.9px")).ended.isEmpty
-- (with no transition ended, the same two styles start one)
#guard (styleChange {} (acRun "19.9px")).anims.size == 1 && (styleChange {} (acRun "19.9px")).liveCss.length == 1

/-! ## Tests: animated values in the cascade (`CSS.withAnimated`; CSS Cascade 4 §6.1) -/

/-- The computed width and colour of the first `div` of a page, with animated values on
it, as `(width, colour of its first child)`. -/
private def cascadeOf (html css : String) (animated : List (String × String × Bool)) : Option (String × String) := do
  let dom := DOM.parseHtmlDocument html
  let rules ← (CSS.parse css).toOption
  let div ← (List.range dom.size).find? fun i => (dom.get i).lname == "div"
  let span ← (List.range dom.size).find? fun i => (dom.get i).lname == "span"
  let state : CSS.ElementState := { animated := animated.map fun (p, v, t) => (div, p, v, t) }
  let styles ← (CSS.computeAll dom rules 1 state).toOption
  let w := match (styles[div]?).map (·.width) with
    | some (.px x) => toString x.toUInt64
    | _ => "?"
  let c := match (styles[span]?).map (·.color) with
    | some c => toString (c.r * 255).toUInt64
    | none => "?"
  return (w, c)

private def pageHtml := "<div style=\"width: 10px\"><span>x</span></div>"
-- no animation: the style attribute
#guard cascadeOf pageHtml "div { width: 5px }" [] == some ("10", "0")
-- an animation is above the style attribute and the rules
#guard cascadeOf pageHtml "div { width: 5px }" [("width", "20px", false)] == some ("20", "0")
-- and below an important declaration
#guard cascadeOf pageHtml "div { width: 5px !important }" [("width", "20px", false)] == some ("5", "0")
-- a transition is above an important declaration
#guard cascadeOf pageHtml "div { width: 5px !important }" [("width", "20px", true)] == some ("20", "0")
-- an animated inherited property reaches the descendants
#guard cascadeOf pageHtml "" [("color", "rgb(255, 0, 0)", false)] == some ("10", "255")
-- the animated values of another element do not apply
#guard ((CSS.withAnimated { animated := [(3, "width", "1px", false)] } (fun _ => [])) 4).isEmpty
#guard ((CSS.withAnimated { animated := [(3, "width", "1px", false)] } (fun _ => [])) 3).length == 1

-- an animated value of the last style change starts no transition when the animation ends
#guard (styleChange (noteAnimated {} [{ node := 7, property := "width", value := "10px" }]) acT).anims.size == 0
-- events: a transition of 2 s is run and started at the first frame, ended after 2 s, then retired
private def acE : Access := acOf [(7, [("width", "20px")])]
  [(7, [("transition-property", "width"), ("transition-duration", "2s"), ("transition-timing-function", "linear")])]
  "" [(7, [("width", "10px")])]
private def sE0 : State := tick (styleChange {} acE)
#guard sE0.events.toList.map (fun e => (e.type, e.name, e.elapsed)) == [("transitionrun", "width", 0), ("transitionstart", "width", 0)]
#guard needsFrame sE0
private def sE1 : State := tick { sE0 with now := Fix.ofInt 1000, events := #[] }
#guard sE1.events.isEmpty && overrides sE1 acE == [{ node := 7, property := "width", value := "15px", transition := true }]
private def sE2 : State := tick { sE1 with now := Fix.ofInt 2500 }
#guard sE2.events.toList.map (fun e => (e.type, e.elapsed)) == [("transitionend", Fix.ofInt 2000)]
-- (the frame's part takes the acts of each animation, `Api.snapshot`: none is left, and
-- with the events sent the page needs no further frame; while acts wait, it does)
private def taken (s : State) : State :=
  { s with events := #[], anims := s.anims.map fun a => { a with player := { a.player with out := [] } } }
#guard overrides sE2 acE == [] && !needsFrame (taken sE2)
#guard needsFrame { sE2 with events := #[] } && sE2.anims.any fun a => !a.player.out.isEmpty
-- a CSS animation: start at the first frame; its element leaves the document: cancel
private def sA0 : State := tick (styleChange {} acA)
#guard sA0.events.toList.map (fun e => (e.type, e.name, e.elapsed)) == [("animationstart", "a1", Fix.ofInt 50000)]
#guard ((tick { sA0 with events := #[] } (fun _ => false)).events.toList.map (·.type)) == ["animationcancel"]


/-! ## Tests: the compositor snapshot against `overridesWhere`

Differential: for each state, at its own time and at later times, the values of the
snapshot (`Compositor.overridesAt`) equal the effect stacks of the state at that time
(`overridesWhere`). A test, not a proof. -/

/-- The snapshot of `s` gives at time `t` what `overridesWhere` gives at time `t`. -/
private def sameAt (s : State) (ac : Access) (t : Int) : Bool :=
  Compositor.overridesAt (Compositor.snapshot s ac) t == overridesWhere { s with now := t } ac (fun _ => true)

private def sameOver (s : State) (ac : Access) (times : List Int) : Bool :=
  times.all fun t => sameAt s ac (Fix.ofInt t)

#guard sameOver sTwo acTwo [0, 1, 999, 25000, 50000, 99999, 150000]
#guard sameOver (styleChange {} acA) acA [0, 1000, 49999, 50000, 120000]
#guard sameOver (styleChange {} acN) acN [0, 3000, 60000]
#guard sameOver (styleChange {} acT) acT [0, 10000, 49000, 51000, 200000]
#guard sameOver sE1 acE [1000, 1500, 1999, 2000, 2500]
#guard sameOver (styleChange {} acD) acD [0, 10, 60000]
-- (overridesAt at the state's own time is `overrides`)
#guard Compositor.overridesAt (Compositor.snapshot sTwo acTwo) sTwo.now == overrides sTwo acTwo

-- transform and opacity, stacked on one element, two animations, three keyframes, an
-- infinite alternate animation and one with a delay
private def acX : Access := acOf [(4, [("transform", "none"), ("opacity", "1")])]
  [(4, [("animation-name", "spin, fade"), ("animation-duration", "2s, 1s"), ("animation-delay", "0s, 500ms"),
        ("animation-iteration-count", "infinite, 1"), ("animation-direction", "alternate, normal"),
        ("animation-timing-function", "ease-in-out, steps(4, end)"), ("animation-fill-mode", "none, both")])]
  ("@keyframes spin {0% {transform: translateX(0px) rotate(0deg)} 40% {transform: translateX(30px) rotate(45deg)} " ++
   "100% {transform: translateX(100px) rotate(90deg)}} @keyframes fade {from {opacity: 0.2} to {opacity: 0.9; transform: scale(2)}}")
private def sX : State := tick (styleChange {} acX)
#guard (overrides sX acX).length == 2
#guard sameOver sX acX [0, 1, 250, 499, 500, 777, 1000, 1499, 1500, 1501, 2000, 2345, 3999, 4000, 7777]
-- eligible once ticked and the events taken; not with a listener, not with a script
-- animation, not with `width`, not before the first frame
#guard compositorEligible (taken sX) false
#guard !compositorEligible (taken sX) true
#guard !compositorEligible sX false
#guard !compositorEligible (styleChange {} acX) false
#guard !compositorEligible (taken (tick (styleChange {} acA))) false
#guard !compositorEligible { taken sX with anims := (taken sX).anims.push {} } false
#guard needsFrame (taken sX) && !wantsFrame (taken sX) false && wantsFrame (taken sX) true

-- More timing cases on the snapshot path (generality check of 2026-12-03, record
-- `docs/designissues/2026-12-03-css-compositor.md`): `animation-composition` add and accumulate,
-- a paused animation, directions reverse and alternate-reverse, a fractional iteration count,
-- a `linear()` easing, `steps(3, jump-none)` with fill backwards, a negative delay with fill both.
-- Each: the snapshot gives `overridesWhere` at 15 times, and a value at 777 ms.
private def times15 : List Int := [0, 1, 250, 499, 500, 777, 1000, 1499, 1500, 1501, 2000, 2345, 3999, 4000, 7777]
private def acM (extra : List (String × String)) (sheet : String)
    (base : List (String × String) := [("transform", "none"), ("opacity", "1")]) : Access :=
  acOf [(4, base)] [(4, [("animation-name", "m"), ("animation-duration", "1s")] ++ extra)] sheet
private def slideM := "@keyframes m {from {transform: translateX(0px)} to {transform: translateX(100px)}}"
private def fadeM := "@keyframes m {from {opacity: 0.2} to {opacity: 0.9}}"
private def sameAndValue (ac : Access) : Bool :=
  let s := tick (styleChange {} ac)
  sameOver s ac times15 && !(Compositor.overridesAt (Compositor.snapshot s ac) (Fix.ofInt 777)).isEmpty
#guard sameAndValue (acM [("animation-composition", "add")] slideM [("transform", "translateY(5px)"), ("opacity", "1")])
#guard sameAndValue (acM [("animation-composition", "accumulate")] slideM [("transform", "translateX(5px)"), ("opacity", "1")])
#guard sameAndValue (acM [("animation-composition", "add")] fadeM [("transform", "none"), ("opacity", "0.5")])
#guard sameAndValue (acM [("animation-play-state", "paused"), ("animation-delay", "-300ms")] slideM)
#guard sameAndValue (acM [("animation-direction", "reverse"), ("animation-iteration-count", "2")] slideM)
#guard sameAndValue (acM [("animation-direction", "alternate-reverse"), ("animation-iteration-count", "3")] slideM)
#guard sameAndValue (acM [("animation-iteration-count", "1.5"), ("animation-fill-mode", "forwards")] slideM)
#guard sameAndValue (acM [("animation-timing-function", "linear(0, 0.25 75%, 1)")] fadeM)
#guard sameAndValue (acM [("animation-timing-function", "steps(3, jump-none)"), ("animation-fill-mode", "backwards"),
  ("animation-delay", "200ms")] fadeM)
#guard sameAndValue (acM [("animation-delay", "-500ms"), ("animation-fill-mode", "both")] slideM)

/-- A snapshot of `s` used at later states: frames at `times` (each a `tick` of the state
before). Where `Compositor.key` is that of `s`, `overridesAt` at the frame's time must be
`overrides` of the frame's state. The answer is the count of such frames (none: a frame
differs), so that a test can ask that the snapshot was used at all. -/
private def laterSame (s : State) (ac : Access) (times : List Int) : Option Nat := Id.run do
  let snap := Compositor.snapshot s ac
  let mut st := s
  let mut n := 0
  for t in times do
    st := tick { st with now := Fix.ofInt t }
    if Compositor.key st == Compositor.key s then
      if Compositor.overridesAt snap st.now != overrides st ac then return none
      n := n + 1
  return some n

#guard (laterSame sX acX [100, 600, 1200, 2600, 5000, 9000]).any (· ≥ 3)
#guard (laterSame (tick (styleChange {} acA)) acA [1000, 20000, 49999, 50000, 120000]).any (· ≥ 3)
#guard (laterSame (tick (styleChange {} acT)) acT [10000, 49000, 51000, 200000]).any (· ≥ 1)
#guard (laterSame sTwo acTwo [1000, 25000, 99999, 150000]).isSome

-- `Compositor.motion`: an opacity animation of 1s after a delay of 500ms, fill both
private def acF : Access := acOf [(4, [("transform", "none"), ("opacity", "1")])]
  [(4, [("animation-name", "fade"), ("animation-duration", "1s"), ("animation-delay", "500ms"),
        ("animation-fill-mode", "both")])]
  "@keyframes fade {from {opacity: 0.2} to {opacity: 0.9}}"
private def snapF : Compositor.Snapshot := Compositor.snapshot (tick (styleChange {} acF)) acF
-- before the delay ends: moving, with a start time; the values stay the same until it
#guard match Compositor.motion snapF (Fix.ofInt 100) with
  | (true, some t) => Compositor.overridesAt snapF (Fix.ofInt 100) == Compositor.overridesAt snapF (t - 1) &&
      Compositor.overridesAt snapF (Fix.ofInt 100) != Compositor.overridesAt snapF (t + Fix.ofInt 100)
  | _ => false
-- active: every time; after the end (fill forwards): nothing moves, the values stay
#guard Compositor.motion snapF (Fix.ofInt 900) == (true, none)
#guard Compositor.motion snapF (Fix.ofInt 5000) == (false, none)
#guard Compositor.overridesAt snapF (Fix.ofInt 5000) == Compositor.overridesAt snapF (Fix.ofInt 99000)
-- an infinite animation moves at any time; an animation past its end (fill none) does not
#guard (Compositor.motion (Compositor.snapshot sX acX) (Fix.ofInt 100000)).1
#guard Compositor.motion (Compositor.snapshot (tick (styleChange {} acA)) acA) (Fix.ofInt 120000) == (false, none)
-- the end of a run with fill forwards: the hold that `tick` sets is not in the key, the snapshot of
-- the state before the end gives the values of the state after it, and the part settles
private def sF1 : State := tick { taken (tick (styleChange {} acF)) with now := Fix.ofInt 800 }
private def sF2 : State := tick { taken sF1 with now := Fix.ofInt 1600 }
#guard sF2.anims.any (·.player.holdTime.isSome) && Compositor.key sF2 == Compositor.key sF1
#guard (laterSame sF1 acF [1200, 1499, 1500, 1600, 3000]).any (· ≥ 5)
#guard (Compositor.snapshot sF2 acF).parts.all fun pt => match pt.settle with
  | .after t _ => t == Fix.ofInt 1500
  | _ => false
#guard Compositor.overridesAt (Compositor.snapshot sF2 acF) (Fix.ofInt 1600) == overrides sF2 acF
-- fill none (`acA`, 50 s from 50 s): no value after the end; with `rests`, the base value at its place
#guard (Compositor.valuesAt (Compositor.snapshot (tick (styleChange {} acA)) acA) (Fix.ofInt 120000)).isEmpty
#guard (Compositor.stackAt (Compositor.snapshot (tick (styleChange {} acA)) acA) (Fix.ofInt 120000) true).map
  (fun (n, p, _, _, r) => (n, p, r)) == [(5, "width", true)]
#guard (Compositor.stackAt (Compositor.snapshot (tick (styleChange {} acA)) acA) (Fix.ofInt 1000) true).all
  fun (_, _, _, _, r) => !r
-- a delay with fill none (`acM`, 500 ms): no value before the start; with `rests`, the base value
-- at its place (`Part.beforeStart`); from the start, the animation's own value
private def acS : Access := acM [("animation-delay", "500ms")] slideM
private def snapS : Compositor.Snapshot := Compositor.snapshot (tick (styleChange {} acS)) acS
#guard (Compositor.valuesAt snapS (Fix.ofInt 100)).isEmpty
#guard (Compositor.stackAt snapS (Fix.ofInt 100) true).map (fun (n, p, _, _, r) => (n, p, r)) == [(4, "transform", true)]
#guard (Compositor.stackAt snapS (Fix.ofInt 700) true).map (fun (n, p, _, _, r) => (n, p, r)) == [(4, "transform", false)]
-- the same animation while its play task waits (no `tick` since the style change): held at the
-- hold time 0, before its start at every time, so the same rest value at its place
private def snapP : Compositor.Snapshot := Compositor.snapshot (styleChange {} acS) acS
#guard snapP.parts.all fun pt => pt.player.startTime.isNone && pt.player.holdTime == some 0
#guard (Compositor.stackAt snapP (Fix.ofInt 100) true).map (fun (n, p, _, _, r) => (n, p, r)) == [(4, "transform", true)]
#guard (Compositor.stackAt snapP (Fix.ofInt 900) true).map (fun (n, p, _, _, r) => (n, p, r)) == [(4, "transform", true)]
-- fill both (`acF`, a delay of 500 ms): the backwards fill gives a value in the delay, so no rest value
#guard (Compositor.stackAt (Compositor.snapshot (tick (styleChange {} acF)) acF) (Fix.ofInt 100) true).all
  fun (_, _, _, _, r) => !r

-- Still windows (`Compositor.stackStill`, stage S1 of section 9.28 of
-- docs/designissues/2026-12-03-bubblepopview-frame-path.md). Its stacks and its motion are those of
-- `stackAt` and `motion`; every whole ms from `t` to the bound (not included) gives the stacks of `t`.
private def stillAgrees (snap : Compositor.Snapshot) (times : List Int) : Bool :=
  times.all fun t =>
    let (st, mo, _) := Compositor.stackStill snap (Fix.ofInt t) true
    st == Compositor.stackAt snap (Fix.ofInt t) true && mo == Compositor.motion snap (Fix.ofInt t)
private def stillHolds (snap : Compositor.Snapshot) (times : List Int) : Bool :=
  times.all fun t =>
    match (Compositor.stackStill snap (Fix.ofInt t) true).2.2 with
    | none => true
    | some u => (List.range (u - t).toNat).all fun k =>
        Compositor.stackAt snap (Fix.ofInt (t + k)) true == Compositor.stackAt snap (Fix.ofInt t) true
private def stillOf (snap : Compositor.Snapshot) (t : Int) : Option Int := (Compositor.stackStill snap (Fix.ofInt t) true).2.2
-- `snapF` (a delay of 500 ms, fill both): before the start, to the start; active with values that
-- change (linear 0.2 to 0.9): no window; after the end (fill forwards): nothing moves, no bound
#guard stillAgrees snapF [0, 100, 499, 500, 900, 1499, 1500, 5000]
#guard stillOf snapF 100 == some 500 && stillOf snapF 900 == none && stillOf snapF 5000 == none
#guard stillHolds snapF [100, 400]
-- a "boil": `step-end`, 720 ms, infinite, translateX at 0%, 33.3% and 66.6% (a neutral keyframe at
-- 100%): each interval holds its first value to its end, and the window ends there
private def acBoil : Access := acOf [(4, [("transform", "none"), ("opacity", "1")])]
  [(4, [("animation-name", "boil"), ("animation-duration", "720ms"), ("animation-timing-function", "step-end"),
        ("animation-iteration-count", "infinite")])]
  "@keyframes boil {0% {transform: translateX(0px)} 33.3% {transform: translateX(2px)} 66.6% {transform: translateX(4px)}}"
private def snapBoil : Compositor.Snapshot := Compositor.snapshot (tick (styleChange {} acBoil)) acBoil
#guard stillAgrees snapBoil [0, 100, 239, 240, 300, 600, 719, 720, 1000]
#guard stillOf snapBoil 100 == some 239 && stillOf snapBoil 300 == some 479 && stillOf snapBoil 600 == some 720
#guard Compositor.overridesAt snapBoil (Fix.ofInt 100) == Compositor.overridesAt snapBoil (Fix.ofInt 238) &&
  Compositor.overridesAt snapBoil (Fix.ofInt 100) != Compositor.overridesAt snapBoil (Fix.ofInt 241)
#guard stillHolds snapBoil [0, 100, 300, 600, 1000]
-- a hold: 1 s, infinite, translateX(0px) at 0% and translateX(10px) at 10% and 100%: no window while
-- the value moves (0% to 10%); from 10% to the end of the iteration, one value
private def acHold : Access := acOf [(4, [("transform", "none"), ("opacity", "1")])]
  [(4, [("animation-name", "hold"), ("animation-duration", "1s"), ("animation-iteration-count", "infinite")])]
  "@keyframes hold {0% {transform: translateX(0px)} 10% {transform: translateX(10px)} 100% {transform: translateX(10px)}}"
private def snapHold : Compositor.Snapshot := Compositor.snapshot (tick (styleChange {} acHold)) acHold
#guard stillAgrees snapHold [0, 50, 100, 500, 999, 1000, 1700]
#guard stillOf snapHold 50 == none && stillOf snapHold 500 == some 1000 && stillOf snapHold 1700 == some 2000
#guard stillHolds snapHold [150, 500, 1700]
-- a slide whose value moves at every time: no window; a paused one does not move: no bound
#guard stillOf (Compositor.snapshot (tick (styleChange {} (acM [] slideM))) (acM [] slideM)) 300 == none
#guard stillOf (Compositor.snapshot (tick (styleChange {} (acM [("animation-play-state", "paused")] slideM)))
  (acM [("animation-play-state", "paused")] slideM)) 300 == none
-- two parts on two nodes, the boil and the delay of `snapF`'s animation: the least of the two bounds
private def acTwoStill : Access := acOf [(4, [("transform", "none"), ("opacity", "1")]),
    (5, [("transform", "none"), ("opacity", "1")])]
  [(4, [("animation-name", "boil"), ("animation-duration", "720ms"), ("animation-timing-function", "step-end"),
        ("animation-iteration-count", "infinite")]),
   (5, [("animation-name", "fade"), ("animation-duration", "1s"), ("animation-delay", "200ms"),
        ("animation-fill-mode", "both")])]
  ("@keyframes boil {0% {transform: translateX(0px)} 33.3% {transform: translateX(2px)} 66.6% {transform: translateX(4px)}}" ++
   " @keyframes fade {from {opacity: 0.2} to {opacity: 0.9}}")
private def snapTwoStill : Compositor.Snapshot := Compositor.snapshot (tick (styleChange {} acTwoStill)) acTwoStill
#guard stillAgrees snapTwoStill [0, 100, 300]
#guard stillOf snapTwoStill 100 == some 200 && stillOf snapTwoStill 300 == none
#guard stillHolds snapTwoStill [0, 100]

/-! ## Zoom unit while an animation runs

A host with a screen of many device pixels for each CSS pixel can draw fewer pixels while the
page moves, and the full number when the picture is still. The engine decides it: the render
reply's `nextZoomUnit` (WebDocument.lean, `withNextZoomUnit`), which the host uses for its next
frame. Measured reason (iPhone, ident page, 2026-12-03): the GPU pass took about 33 ms at 3
device pixels for each CSS pixel and at most 16.7 ms at 2. -/
namespace Zoom

/-- Kind: definition (a policy, not a theorem).
Zoom unit (hundredths of a device pixel for each CSS pixel) for the next frame.
`screen`: the screen's own zoom unit. `cap`: the highest zoom unit while an animation runs
(0 = no rule). `moving`: an animation runs now or starts within the hold time (`movingSoon`).
A cap below 100 counts as 100. -/
def nextZoomUnit (screen cap : Nat) (moving : Bool) : Nat :=
  if moving && cap != 0 then min screen (max cap 100) else screen

/-- The hold time (ms of the script clock): an animation that starts within this time counts
as moving, so the host does not switch to the screen's zoom unit for a short pause. -/
def holdMs : Int := 1000

/-- Kind: definition. True when `running` (the reply's `nativeAnimation`: a value changes
after this frame's time), or when the compositor's next start `next` (the reply's
`compositorNextMs`) is at most `holdMs` after the frame's time `now` (`timelineMs`). -/
def movingSoon (running : Bool) (next now : Option Int) : Bool :=
  running || match next, now with
    | some n, some t => decide (n - t ≤ holdMs)
    | _, _ => false

/-- Invariant. Says: the next zoom unit is never above the screen's own zoom unit.
Does not say: that a host must draw at less than the screen's zoom unit, or that a lower zoom
unit is faster on every device. -/
theorem nextZoomUnit_le_screen (s c : Nat) (m : Bool) : nextZoomUnit s c m ≤ s := by
  unfold nextZoomUnit
  split <;> omega

/-- Invariant. Says: when nothing moves, the next zoom unit is the screen's own, so a still
picture is drawn at full resolution.
Does not say: that a host draws a frame when nothing moves (the host's idle rule decides). -/
theorem nextZoomUnit_still (s c : Nat) : nextZoomUnit s c false = s := by
  simp [nextZoomUnit]

/-- Invariant. Says: with cap 0 (the rule off) the next zoom unit is the screen's own.
Does not say: that the rule is off by default; the host chooses the cap. -/
theorem nextZoomUnit_off (s : Nat) (m : Bool) : nextZoomUnit s 0 m = s := by
  simp [nextZoomUnit]

/-- Invariant. Says: on a screen of at least one device pixel for each CSS pixel, the next
zoom unit is at least 100, whatever the cap.
Does not say: that 100 is a good cap, or anything of a screen below 100. -/
theorem nextZoomUnit_ge (s c : Nat) (m : Bool) (h : 100 ≤ s) : 100 ≤ nextZoomUnit s c m := by
  unfold nextZoomUnit
  split <;> omega

-- the hypothesis of `nextZoomUnit_ge` holds on a phone (rule 10 of the theorem record)
example : 100 ≤ nextZoomUnit 300 50 true := nextZoomUnit_ge 300 50 true (by decide)

#guard nextZoomUnit 300 200 true == 200
#guard nextZoomUnit 300 200 false == 300
#guard nextZoomUnit 300 0 true == 300
#guard nextZoomUnit 200 300 true == 200
#guard nextZoomUnit 300 50 true == 100
#guard nextZoomUnit 300 100 true == 100
#guard movingSoon true none none
#guard !movingSoon false none (some 5000)
#guard movingSoon false (some 6000) (some 5000)
#guard !movingSoon false (some 6001) (some 5000)
#guard movingSoon false (some 4000) (some 5000)
#guard !movingSoon false (some 6000) none

end Zoom

end L4Factoidal.Rendering.Animation
