/-
L4Factoidal.HTML.CloseWatchers — the close watcher manager of a window (HTML §6.10.2 "Close
watcher infrastructure").

Specification: HTML Living Standard §6.10.1 (close requests), §6.10.2 (the close watcher
manager: groups, allowed number of groups, next user interaction allows a new group;
establish, destroy, request to close, process close watchers), §6.4.1 (history-action
activation).

A close watcher is named by a number that the page objects give it (a dialog's, an auto
popover's, a `CloseWatcher` object's). The cancel and close actions fire events, so they run
in the page objects; every decision of the manager is here: the group a new watcher joins,
whether the cancel action may prevent the close, which watchers a close request reaches and in
which order, and the effect of user activation. The page objects keep the manager as its wire
form (`encode`) and ask through `node_query` op 174 on the document (`answer`).
-/
namespace L4Factoidal.HTML.CloseWatchers

/-- "Each Window has a close watcher manager, which is a struct with the following items:
Groups, a list of lists of close watchers, initially empty. Allowed number of groups, a
number, initially 1. Next user interaction allows a new group, a boolean, initially true."
`activation` is the window's history-action activation (HTML §6.4.1: the last activation
timestamp differs from the last history-action activation timestamp). -/
structure Manager where
  groups : List (List Nat) := []
  allowed : Nat := 1
  nextAllowsNew : Bool := true
  activation : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- "A close watcher closeWatcher is active if closeWatcher's window's close watcher
manager's groups contains any list which contains closeWatcher." -/
def active (m : Manager) (w : Nat) : Bool := m.groups.any (·.contains w)

/-- "Establish a close watcher": "If manager's groups's size is less than manager's allowed
number of groups, then append « closeWatcher » to manager's groups. Otherwise: ... Append
closeWatcher to manager's groups's last item. Set manager's next user interaction allows a new
group to true." -/
def establish (m : Manager) (w : Nat) : Manager :=
  let groups :=
    if m.groups.length < m.allowed then m.groups ++ [[w]]
    else match m.groups.reverse with
      | [] => [[w]]
      | last :: rest => (rest.reverse) ++ [last ++ [w]]
  { m with groups, nextAllowsNew := true }

/-- "Destroy a close watcher": "For each group of manager's groups: remove closeWatcher from
group. Remove any item from manager's groups that is empty." -/
def destroy (m : Manager) (w : Nat) : Manager :=
  { m with groups := (m.groups.map (·.filter (· != w))).filter (!·.isEmpty) }

/-- "Notify the close watcher manager about user activation": "If manager's next user
interaction allows a new group is true, then increment manager's allowed number of groups. Set
manager's next user interaction allows a new group to false." The window has history-action
activation from then on, until it is consumed. -/
def notifyActivation (m : Manager) : Manager :=
  { m with allowed := if m.nextAllowsNew then m.allowed + 1 else m.allowed, nextAllowsNew := false,
           activation := true }

/-- "Consume history-action user activation". -/
def consume (m : Manager) : Manager := { m with activation := false }

/-- Step 6 of "request to close": "Let canPreventClose be true if
requireHistoryActionActivation is false, or if window's close watcher manager's groups's size
is less than window's close watcher manager's allowed number of groups, and window has
history-action activation; otherwise false." -/
def canPreventClose (m : Manager) (requireHistory : Bool) : Bool :=
  !requireHistory || (decide (m.groups.length < m.allowed) && m.activation)

/-- The watchers that "process close watchers" reaches, in order: "Let group be the last item
in window's close watcher manager's groups. For each closeWatcher of group, in reverse
order". The page objects request to close each one (with requireHistoryActionActivation true)
until one answers false. -/
def processOrder (m : Manager) : List Nat :=
  match m.groups.getLast? with
  | some g => g.reverse
  | none => []

/-- The last step of "process close watchers": "If window's close watcher manager's allowed
number of groups is greater than 1, decrement it by 1." -/
def processEnd (m : Manager) : Manager :=
  { m with allowed := if m.allowed > 1 then m.allowed - 1 else m.allowed }

/-! ## Wire form -/

private def bit (b : Bool) : String := if b then "1" else "0"

/-- "allowed nextAllowsNew activation groups", groups as "1,2;3" (`;` between groups). -/
def encode (m : Manager) : String :=
  s!"{m.allowed} {bit m.nextAllowsNew} {bit m.activation} " ++
    ";".intercalate (m.groups.map fun g => ",".intercalate (g.map toString))

/-- The inverse of `encode`; the empty string or a form it does not read is a new manager. -/
def decode (s : String) : Manager :=
  match s.splitOn " " with
  | [a, n, h, gs] =>
    let groups := if gs.isEmpty then [] else
      (gs.splitOn ";").map fun g => (g.splitOn ",").filterMap String.toNat?
    { allowed := (a.toNat?.getD 1).max 1, nextAllowsNew := n == "1", activation := h == "1",
      groups := groups.filter (!·.isEmpty) }
  | _ => {}

/-- Wire form for the page objects (`node_query` op 174 on the document, `q` = "w", the
command, U+0000, the manager's wire form). The answer is the result, U+0000, the manager after
the command. Commands: "e N" establish watcher N; "d N" destroy it; "a" user activation; "x"
consume history-action activation; "? N" whether N is active ("1" or "0"); "c N R" request
to close N, with R "1" when history-action activation is required: "" when the request does
nothing (N not active), else whether its cancel action may prevent the close ("1" or "0");
"p" the watchers that a close request reaches, in order ("1,2"); "q" the end of processing. -/
def answer (q : String) : String :=
  match q.splitOn "\x00" with
  | [cmd, st] =>
    let m := decode st
    let out := fun (r : String) (m : Manager) => r ++ "\x00" ++ encode m
    match cmd.splitOn " " with
    | ["e", w] => match w.toNat? with | some w => out "" (establish m w) | none => out "" m
    | ["d", w] => match w.toNat? with | some w => out "" (destroy m w) | none => out "" m
    | ["a"] => out "" (notifyActivation m)
    | ["x"] => out "" (consume m)
    | ["?", w] => out (bit ((w.toNat?.map (active m)).getD false)) m
    | ["c", w, r] =>
      match w.toNat? with
      | some w => out (if active m w then bit (canPreventClose m (r == "1")) else "") m
      | none => out "" m
    | ["p"] => out (",".intercalate ((processOrder m).map toString)) m
    | ["q"] => out "" (processEnd m)
    | _ => out "" m
  | _ => ""

/-! ## What is proved -/

/-- Says: a watcher that was destroyed is not active, so neither a close request nor a
`requestClose()` reaches it. -/
theorem destroy_not_active (m : Manager) (w : Nat) : active (destroy m w) w = false := by
  simp only [active, destroy, List.any_eq_false]
  intro g hg
  have ⟨g', _, hg'⟩ := List.mem_map.mp (List.mem_filter.mp hg).1
  subst hg'
  simp [List.mem_filter]

/-- Says: when history-action activation is required and the window does not have it, the
cancel action can not prevent the close: a page can not keep a close request of the user from
closing its dialog without an activation between. Does not say: anything when activation is
not required (`requestClose()`, light dismiss). -/
theorem no_prevent_without_activation (m : Manager) (h : m.activation = false) :
    canPreventClose m true = false := by
  simp [canPreventClose, h]

/-- Says: when activation is not required (a page's own `requestClose()`), the cancel action
may always prevent the close. -/
theorem prevent_when_not_required (m : Manager) : canPreventClose m false = true := by
  simp [canPreventClose]

/-- Says: establishing a watcher makes it active. -/
theorem establish_active (m : Manager) (w : Nat) : active (establish m w) w = true := by
  unfold establish active
  split
  · simp
  · split <;> simp

/-- Says: establishing adds a group only when the manager allows one more; else the number of
groups stays (the watcher joins the last group). -/
theorem establish_groups (m : Manager) (w : Nat) (h : m.allowed ≤ m.groups.length) (hne : m.groups ≠ []) :
    (establish m w).groups.length = m.groups.length := by
  unfold establish
  simp only [show ¬ m.groups.length < m.allowed from by omega, if_false]
  split
  · rename_i hr; simp_all
  · rename_i last rest hr
    have : m.groups.length = rest.length + 1 := by
      have := congrArg List.length hr; simpa using this
    simp [this]

/-! ## Tests -/

private def m0 : Manager := {}
private def two : Manager := establish (establish m0 1) 2
private def twoActivated : Manager := establish (notifyActivation (establish m0 1)) 2

-- two watchers with no activation between share a group: one close request reaches both,
-- newest first
#guard processOrder two == [2, 1]
-- an activation between gives the second its own group: a close request reaches only it
#guard processOrder twoActivated == [2]
#guard twoActivated.groups == [[1], [2]]
-- two activations with no watcher between allow only one new group
#guard (notifyActivation (notifyActivation m0)).allowed == 2
#guard canPreventClose (establish m0 1) true == false
#guard canPreventClose (establish (notifyActivation m0) 1) true == true
#guard canPreventClose (establish m0 1) false == true
#guard (destroy two 1).groups == [[2]]
#guard (destroy (establish m0 1) 1).groups == []
#guard (processEnd (notifyActivation m0)).allowed == 1
#guard decode (encode twoActivated) == twoActivated
#guard decode "" == m0
#guard answer ("e 3\x00" ++ encode m0) == "\x001 1 0 3"
#guard answer ("p\x00" ++ "1 1 0 1,2") == "2,1\x001 1 0 1,2"
#guard answer ("c 2 1\x00" ++ "2 0 1 1") == "\x002 0 1 1"
#guard answer ("c 1 1\x00" ++ "2 0 1 1") == "1\x002 0 1 1"

end L4Factoidal.HTML.CloseWatchers
