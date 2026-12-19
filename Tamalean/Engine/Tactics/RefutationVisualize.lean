module

public import Tamalean.Engine.Search.RefutationGraph
public import Tamalean.Engine.Tactics.RefutationInteractive
public import ProofWidgets.Component.HtmlDisplay
public import ProofWidgets.Component.OfRpcMethod
public import ProofWidgets.Component.MakeEditLink
public import ProofWidgets.Component.Panel.Basic
public meta import Tamalean.Engine.Search.RefutationGraph
public meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# A Tamarin-style view of the refutation state

The constraint context is rendered the way Tamarin's GUI renders a (partial)
dependency graph: one box per **rule instance** (title band with the rule name,
premise cells above, produced state/facts below, actions inside), and an arrow
per **direct happens-before** edge (`#a < #b`), labelled with the facts the
earlier step supplies.  Slots identified by an equality constraint (`#a = #b`)
are merged into a single box, exactly as Tamarin displays one node per rule
instance.  Alongside it goes Tamarin's other half: the **applicable steps** —
every accepted move of the verified search, in the order the automation tries
them (bare `chase` applies the first), each named as the very tactic that
selects it.

Three ways to see it:

* `tamarin_panel` (`show_panel_widgets [local TamarinPanel]`, with `trace.tamalean.step` on) — the
  panel appears for **every goal**, no tactic calls in the script, and each
  applicable step is a **link that inserts that tactic** into the proof.  It
  renders on demand in the language server, so it costs nothing at build time.
* `visualize [using S]` — the same panel anchored at one tactic, plus a
  plain-text rendering for message views (CI logs, non-interactive readers).
* `steps? [using S]` — the applicable steps as text plus "try this"
  suggestions, without the graph.

The always-on panel computes its steps with the registry's source table and graph
sources, as the step tactics read them (`stepData`), and no handwritten source (it is
attached to a goal, not to a tactic, so there is no `using` clause to read); a proof
that adds sources should read its steps from `steps? using …`, whose suggestions carry
the clause along.

Everything here is *display only*: nothing changes the goal and nothing is
trusted — the renderings are computable functions of the reflected context,
evaluated through the same compiled `evalExpr` bridge as `certify`'s outcome
messages.  The graph model, its text rendering and the rendering of a move as its
tactic are `RefutationGraph`'s, which the search's dead-end reports use too.
-/

public meta section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Interactive.Visualize

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Refutation.Graph

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## SVG rendering (Tamarin-style boxes) -/

private def esc (s : String) : String :=
  s.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;"

/-- Approximate monospace text width in px at font-size 12. -/
private def tw (s : String) : Nat := s.length * 8 + 14

private def cellH : Nat := 20
private def bandH : Nat := 22

/-- Row of Tamarin-style cells (premises above / state below the title band). -/
private def cellRow (x y : Nat) (fill stroke : String) (cells : List String) : String × Nat :=
  let step := fun (acc : String × Nat) (c : String) =>
    let (svg, cx) := acc
    let w := tw c
    (svg ++
      s!"<rect x='{cx}' y='{y}' width='{w}' height='{cellH}' rx='4' fill='{fill}' stroke='{stroke}'/>" ++
      s!"<text x='{cx + w / 2}' y='{y + 14}' text-anchor='middle' font-size='11' fill='#333'>{esc c}</text>",
      cx + w + 6)
  cells.foldl step ("", x)

private def rowWidth (cells : List String) : Nat :=
  match cells with
  | [] => 0
  | _ => (cells.foldl (fun acc c => acc + tw c + 6) 0) - 6

/-- One rule-instance box.  Returns the SVG plus the box's width and height. -/
private def nodeSvg (x y : Nat) (n : Node) : String × Nat × Nat :=
  let title := s!"{titleOf n}  {slotsLabel n}"
  let undet := n.rules.isEmpty
  let acts := rowActions n
  let actLine := String.intercalate "  " acts
  let widths := [rowWidth n.premises, tw title + 8, tw actLine + 8, rowWidth n.facts]
  let w := (widths.foldl Nat.max 0) + 16
  let premH := if n.premises.isEmpty then 0 else cellH + 4
  let actH := if acts.isEmpty then 0 else cellH
  let factH := if n.facts.isEmpty then 0 else cellH + 4
  let h := premH + bandH + actH + factH + 8
  let bandFill := if undet then "#8a8f98" else "#5b7fb9"
  let border := if undet then "stroke-dasharray='5,3' stroke='#8a8f98'" else "stroke='#3f588a'"
  let frame := s!"<rect x='{x}' y='{y}' width='{w}' height='{h}' rx='6' fill='#ffffff' {border}/>"
  let (premSvg, _) := cellRow (x + 8) (y + 4) "#fdf6d8" "#b8a95e" n.premises
  let bandY := y + premH + 4
  let band :=
    s!"<rect x='{x + 2}' y='{bandY}' width='{w - 4}' height='{bandH}' rx='4' fill='{bandFill}'/>" ++
    s!"<text x='{x + w / 2}' y='{bandY + 15}' text-anchor='middle' font-size='12' font-weight='bold' fill='#ffffff'>{esc title}</text>"
  let actY := bandY + bandH
  let actSvg :=
    if acts.isEmpty then ""
    else
      s!"<text x='{x + w / 2}' y='{actY + 14}' text-anchor='middle' font-size='11' font-style='italic' fill='#3f588a'>{esc actLine}</text>"
  let (factSvg, _) := cellRow (x + 8) (actY + actH + 2) "#e3efe3" "#7ba37b" n.facts
  (frame ++ premSvg ++ band ++ actSvg ++ factSvg, w, h)

private def stepsHeader (steps : List (String × String)) : String :=
  if steps.isEmpty then "no applicable steps — the search is stuck here"
  else "applicable steps (chase = 1.):"

/-- Pixel width the applicable-steps block needs. -/
private def stepsWidth (steps : List (String × String)) : Nat :=
  let lens := steps.map fun (t, d) =>
    (if t.isEmpty then "(chase)" else t).length + d.length + 8
  (lens.foldl Nat.max (stepsHeader steps).length) * 7 + 48

/-- The applicable-steps block appended below the graph; `y` is the starting
baseline.  Returns the fragment and the next free `y`. -/
private def stepsSvg (y : Nat) (steps : List (String × String)) : String × Nat := Id.run do
  let mut yy := y + 20
  let mut out :=
    s!"<text x='16' y='{yy}' font-size='12' font-weight='bold' fill='#333'>{esc (stepsHeader steps)}</text>"
  yy := yy + 20
  let mut i : Nat := 1
  for (t, d) in steps do
    let tt := if t.isEmpty then "(chase)" else t
    let pre := s!"{i}. "
    out := out ++
      s!"<text x='24' y='{yy}' font-size='11' fill='#1a4a7a'>{pre}</text>" ++
      s!"<text x='{24 + pre.length * 7}' y='{yy}' font-size='11' font-weight='bold' fill='#1a4a7a'>{esc tt}</text>" ++
      s!"<text x='{24 + (pre ++ tt).length * 7 + 10}' y='{yy}' font-size='11' fill='#555'>— {esc d}</text>"
    yy := yy + 17
    i := i + 1
  return (out, yy)

/-- The full SVG document: layered boxes, cubic happens-before arrows with
fact labels, notes, and — when `steps?` is given — the applicable-steps block.
The widget passes `none`: it renders the steps itself, as clickable links. -/
def renderSvg (g : Graph) (steps? : Option (List (String × String))) : String := Id.run do
  let steps := steps?.getD []
  -- first pass: measure boxes
  let measured := g.layers.map fun layer =>
    layer.map fun rep =>
      let n := nodeAt g rep
      let (_, w, h) := nodeSvg 0 0 n
      (rep, n, w, h)
  let layerWidths := measured.map fun l =>
    match l with
    | [] => 0
    | _ => (l.foldl (fun acc (_, _, w, _) => acc + w + 50) 0) - 50
  let maxW := layerWidths.foldl Nat.max 300
  -- notes and edge labels are drawn as raw text: reserve width for them too
  let notesW := (g.notes.map String.length).foldl Nat.max 0 * 7 + 32
  let edgeLabelW := (g.edges.map fun (_, _, ls) =>
    (String.intercalate ", " ls).length).foldl Nat.max 0 * 7 + 120
  let canvasW := Nat.max (Nat.max (maxW + 60) (if steps?.isSome then stepsWidth steps else 0))
    (Nat.max notesW edgeLabelW)
  -- second pass: place boxes
  let mut boxes : List (Nat × Nat × Nat × Nat × Nat) := []  -- rep, x, y, w, h
  let mut body := ""
  let mut y := 30
  for (layer, lw) in measured.zip layerWidths do
    let mut x := (canvasW - lw) / 2
    let mut maxH := 0
    for (rep, n, w, h) in layer do
      let (svg, _, _) := nodeSvg x y n
      body := body ++ svg
      boxes := (rep, x, y, w, h) :: boxes
      x := x + w + 50
      maxH := Nat.max maxH h
    y := y + maxH + 70
  -- edges
  let mut edgeSvg := ""
  for (a, b, labels) in g.edges do
    match boxes.find? (fun (r, _, _, _, _) => r == a),
          boxes.find? (fun (r, _, _, _, _) => r == b) with
    | some (_, ax, ay, aw, ah), some (_, bx, by_, bw, _) =>
      let sx := ax + aw / 2
      let sy := ay + ah
      let dx := bx + bw / 2
      let dy := by_
      edgeSvg := edgeSvg ++
        s!"<path d='M {sx} {sy} C {sx} {sy + 30}, {dx} {dy - 30}, {dx} {dy}' fill='none' stroke='#4a4a4a' stroke-width='1.4' marker-end='url(#arr)'/>"
      unless labels.isEmpty do
        let lab := String.intercalate ", " labels
        edgeSvg := edgeSvg ++
          s!"<text x='{(sx + dx) / 2 + 8}' y='{(sy + dy) / 2}' font-size='10' fill='#7a5c00'>{esc lab}</text>"
    | _, _ => pure ()
  -- notes
  let mut noteSvg := ""
  for note in g.notes do
    noteSvg := noteSvg ++
      s!"<text x='16' y='{y}' font-size='11' font-style='italic' fill='#555'>{esc note}</text>"
    y := y + 16
  let (stepsBlock, y') := if steps?.isSome then stepsSvg y steps else ("", y)
  y := y'
  let canvasH := y + 10
  return (
    s!"<svg xmlns='http://www.w3.org/2000/svg' width='{canvasW}' height='{canvasH}' viewBox='0 0 {canvasW} {canvasH}' font-family='ui-monospace,SFMono-Regular,Menlo,monospace'>" ++
    "<defs><marker id='arr' markerWidth='9' markerHeight='9' refX='7' refY='4' orient='auto'><path d='M0,0 L8,4 L0,8 z' fill='#4a4a4a'/></marker></defs>" ++
    s!"<rect x='0' y='0' width='{canvasW}' height='{canvasH}' fill='#fafbfd' stroke='#d5d9e0'/>" ++
    body ++ edgeSvg ++ noteSvg ++ stepsBlock ++ "</svg>")

/-! ## Applicable steps (Tamarin's proof-method list)

The goal moves the search takes, in its heuristic's order, are Tamarin's "applicable proof
methods" — bare `chase` and the synthesizer apply the first.  Here each is rendered back into the
*named tactic* that selects exactly it (`renderStep`: `chase Psk`, `origin Secret #2`, `collide 7`,
…), so the printed text can be pasted (or clicked, via `steps?`) verbatim. -/

/-- Tamarin's applicable-steps list at `ctx`, from the memo the leaf carries
(`Search.Memo.ofLeaf`), as bare `chase` reads it: the move of the simplification tiers where one
is pending (a step leaves none that costs no fuel), then every goal move the search takes, group
by group, each in the heuristic's order, so that an open goal stays listed until it is solved.
The head entry is what bare `chase` applies; an unnamed head move is labelled `chase` itself. -/
def nextSteps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) : List (String × String) :=
  let memo := Search.Memo.ofLeaf ctx
  let next := Supply.ofCtx ctx
  let goals := Search.firstOfEach ((Search.goalGroups registry D ctx memo next).flatMap fun t =>
    t.get.filterMap Search.GoalMove.taken)
  let moves := match Search.simplificationMove? registry D ctx memo next with
    | some m => if m.1.dataChecked then m :: goals.filter (·.1 != m.1) else goals
    | none => goals
  match moves.map (renderStep ctx) with
  | [] => []
  | (t, d) :: rest => (if t.isEmpty then "chase" else t, d) :: rest

/-- The applicable steps as text; `deadEnd` is the dead end's headline when there are none. -/
private def renderStepsText (steps : List (String × String)) (deadEnd : Option String := none) :
    String := Id.run do
  if steps.isEmpty then
    return "no applicable steps — the search is stuck here\n"
      ++ (match deadEnd with
        | some d => s!"dead end: {d}\n"
        | none => "")
  let mut out := "applicable steps (bare `chase` applies the first):\n"
  let mut i : Nat := 1
  for (t, d) in steps do
    let tt := if t.isEmpty then "(unnamed — bare `chase` applies it when first)" else t
    out := out ++ s!"  {i}. {tt} — {d}\n"
    i := i + 1
  return out

/-- The full Tamarin-style panel for a context: dependency graph plus the
applicable-steps list, as `(plain text, SVG)`. -/
def renderPanel (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) : String × String :=
  let g := buildGraph ctx
  let steps := nextSteps registry D ctx
  let deadEnd := if steps.isEmpty then Search.nodeDeadEnd? registry D ctx else none
  (renderText g ++ renderStepsText steps deadEnd, renderSvg g (some steps))

/-- Everything the widget layer needs, in one compiled evaluation: the plain-text
panel, the graph SVG *without* the steps block (the infoview renders those as
clickable links instead), and the steps themselves. -/
def renderForWidget (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) : String × String × List (String × String) :=
  let g := buildGraph ctx
  let steps := nextSteps registry D ctx
  let deadEnd := if steps.isEmpty then Search.nodeDeadEnd? registry D ctx else none
  (renderText g ++ renderStepsText steps deadEnd, renderSvg g none, steps)

end Tamalean.Engine.Refutation.Interactive.Visualize

/-! ## The tactic -/

namespace Tamalean.Engine.Refutation.Interactive

open Lean Lean.Meta Lean.Elab.Tactic

private unsafe def evalStringPairImpl (e : Expr) : MetaM (String × String) := do
  evalExpr (String × String) (← mkAppM ``Prod #[mkConst ``String, mkConst ``String])
    (← SearchCompiled.boxSymbols e)

@[implemented_by evalStringPairImpl]
private def evalStringPair (_e : Expr) : MetaM (String × String) :=
  return ("", "")

/-- Reject open terms with an actionable message before they reach the compiled
`evalExpr` bridge (which would fail with a raw kernel error). -/
private def guardClosed (tac what : String) (e : Expr) : TacticM Unit := do
  if e.hasFVar || e.hasExprMVar then
    throwError "{tac}: the {what} must be a closed literal (as produced by \
      `refute_enter` and the step tactics), but it mentions local hypotheses or \
      metavariables:{indentExpr e}"

private unsafe def evalStepsImpl (e : Expr) : MetaM (List (String × String)) := do
  let strTy := mkConst ``String
  evalExpr (List (String × String))
    (← mkAppM ``List #[← mkAppM ``Prod #[strTy, strTy]]) (← SearchCompiled.boxSymbols e)

@[implemented_by evalStepsImpl]
private def evalSteps (_e : Expr) : MetaM (List (String × String)) :=
  return []

private unsafe def evalDeadEndImpl (e : Expr) : MetaM (Option String) := do
  evalExpr (Option String) (← mkAppM ``Option #[mkConst ``String]) (← SearchCompiled.boxSymbols e)

@[implemented_by evalDeadEndImpl]
private def evalDeadEnd (_e : Expr) : MetaM (Option String) :=
  return none

/-- `steps?` — Tamarin's applicable-proof-methods list for the current context
(`nextSteps`): a pending simplification, then every goal move the search takes, in the order it
tries them (bare `chase` applies the first).  Each named step is offered as a clickable "try this"
suggestion that replaces the `steps?` call; unnamed entries are the ones a
bare `chase` (head position) or `saturate` performs. -/
def stepsCore (usingStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, _dt, ctx) ← parseInteractiveGoal g
    guardClosed "steps?" "context" ctx
    guardClosed "steps?" "registry" registry
    let using? ← elabUsing sig usingStx?
    if let some U := using? then guardClosed "steps?" "graph-source list" U
    -- suggestions must run under the sources this listing was computed with:
    -- carry an explicit `using` clause along when one was given
    let usingSuffix :=
      match usingStx? >>= fun s => s.reprint with
      | some s => s!" using {s.trimAscii}"
      | none => ""
    let D := (← stepData "steps?" registry using?).D
    let steps ← evalSteps (← mkAppM ``Visualize.nextSteps #[registry, D, ctx])
    if steps.isEmpty then
      let deadEnd ← evalDeadEnd (← mkAppM ``Search.nodeDeadEnd? #[registry, D, ctx])
      logInfo m!"no applicable steps — the search is stuck here; inspect the context \
        with `visualize`, or close the leaf in Lean's context (`grind_leaf`, or `realize` \
        and by hand)\
        {match deadEnd with | some d => s!"\ndead end: {d}" | none => ""}"
      return
    let openGoals := (← getGoals).length
    let scope := if openGoals ≤ 1 then "" else s!" for goal 1 of {openGoals}"
    let mut lines := #[m!"applicable steps{scope} (bare `chase` applies the first):"]
    let mut i : Nat := 1
    for (t, d) in steps do
      let tt := if t.isEmpty then "(unnamed — bare `chase` applies it when first)"
        else s!"`{t}{usingSuffix}`"
      lines := lines.push m!"\n  {i}. {tt} — {d}"
      i := i + 1
    logInfo (MessageData.joinSep lines.toList "")
    let mut seen : List String := []
    let mut sugg : Array Lean.Meta.Tactic.TryThis.Suggestion := #[]
    for (t, d) in steps do
      unless t.isEmpty || seen.contains t do
        seen := t :: seen
        sugg := sugg.push { suggestion := .string (t ++ usingSuffix), postInfo? := some s!" -- {d}" }
    unless sugg.isEmpty do
      Lean.Meta.Tactic.TryThis.addSuggestions (← getRef) sugg (header := "Applicable steps:")

/-- `steps? [using S]` — Tamarin's applicable-proof-methods list for the current leaf, each
named step offered as a "try this" suggestion. -/
syntax (name := stepsStx) "steps?" (" using " term)? : tactic

elab_rules : tactic
  | `(tactic| steps? $[using $srcs]?) => stepsCore (srcs.map (·.raw))

-- `steps?` is display-only by design.  The engine imports no Mathlib, so the root of the proof
-- library, `Tamalean/Metatheory.lean`, exempts it from Mathlib's unused-tactic linter.

/-! ## The always-on panel

`tamarin_panel` (or ProofWidgets' `with_panel_widgets [TamarinPanel]`) shows the
graph **for every goal**, with no tactic call in the script: the picture and the
applicable steps simply appear next to the tactic state wherever the cursor is.
Rendering happens on demand in the language server — it costs nothing at build
time — and each step is a link that inserts that very tactic into the proof. -/

private unsafe def evalWidgetDataImpl (e : Expr) :
    MetaM (String × String × List (String × String)) := do
  let strTy := mkConst ``String
  let pairTy ← mkAppM ``Prod #[strTy, strTy]
  let ty ← mkAppM ``Prod #[strTy, ← mkAppM ``Prod #[strTy, ← mkAppM ``List #[pairTy]]]
  evalExpr (String × String × List (String × String)) ty (← SearchCompiled.boxSymbols e)

@[implemented_by evalWidgetDataImpl]
private def evalWidgetData (_e : Expr) :
    MetaM (String × String × List (String × String)) :=
  return ("", "", [])

section Panel
open ProofWidgets Lean.Server Lean.Lsp

/-- Props of the always-on panel: just the standard panel props (goals + cursor). -/
structure TamarinPanelProps extends PanelWidgetProps
  deriving RpcEncodable

/-- Rendered panels, keyed by the content they were rendered from.  The infoview
re-runs the RPC on every cursor move (the cursor is part of the panel props),
but the picture only depends on the goal — so render each context once. -/
initialize panelCache :
    IO.Ref (Std.HashMap UInt64 (String × List (String × String))) ← IO.mkRef {}

/-- Render the panel for the **main** goal — the one an inserted tactic will act
on.  `none` means "not a refutation goal" (an ordinary Lean goal: the panel stays
out of the way); `some (.error msg)` is a genuine failure, reported as such
rather than disguised as "no refutation goal". -/
private def renderGoal? (goals : Array Lean.Widget.InteractiveGoal) :
    RequestM (Option (Except String (String × List (String × String)))) := do
  let some g := goals[0]? | return none
  g.ctx.val.runMetaM {} do
    g.mvarId.withContext do
      let some (registry, ctx) ← (do
          try
            let (_sig, registry, _dt, ctx) ← parseInteractiveGoal g.mvarId
            if ctx.hasFVar || ctx.hasExprMVar || registry.hasFVar || registry.hasExprMVar then
              return none
            return some (registry, ctx)
          catch _ => return none)
        | return none
      -- the search runs with the data of the criteria of the goal's `hnonredundant`, with the
      -- registry's graph sources, which is part of the key; a goal without the
      -- hypothesis is not one the step tactics work on
      let some D ← (try pure (some (← stepData "tamarin_panel" registry).D)
          catch _ => pure none) | return none
      let key := mixHash (mixHash (hash ctx) (hash registry)) (hash D)
      if let some hit := (← panelCache.get)[key]? then
        return some (.ok hit)
      try
        -- the applicable-steps search is the same computation `chase` runs; a
        -- display panel must not be cut short by the default heartbeat budget
        let (_txt, svg, steps) ← Refutation.Checker.unlimited <|
          evalWidgetData (← Lean.Meta.mkAppM ``Visualize.renderForWidget #[registry, D, ctx])
        panelCache.modify fun c => (if c.size > 128 then {} else c).insert key (svg, steps)
        return some (.ok (svg, steps))
      catch e =>
        return some (.error (← e.toMessageData.toString))

/-- UTF-16 length, the unit LSP character offsets are measured in. -/
private def utf16Len (s : String) : Nat :=
  s.foldl (fun n c => n + c.utf16Size.toNat) 0

private def isBlankLine (s : String) : Bool :=
  s.all fun c => c == ' ' || c == '\t' || c == '\r'

/-- Where a clicked step should land, given the cursor.  Three cases, matching
how Lean picks which goal state to show:

* cursor inside a line's leading whitespace — that is the state *before* the
  line's tactic, so the new tactic goes *above* it;
* cursor on a blank line — the state after the preceding tactic: fill the line;
* otherwise — the state after the line's tactic: open a line below.

The indentation is the enclosing block's: a focus bullet (`· tac`) opens a block
whose body sits past the bullet, and a blank line borrows the nearest non-blank
line above (indenting to column 0 would end the `by` block). -/
private def insertionFor (source : String) (pos : Lsp.Position) : Lsp.Range × (String → String) :=
  let lines := source.splitOn "\n"
  let strip := fun (s : String) => (s.dropEndWhile (· == '\r')).copy
  let cur := strip (lines.getD pos.line "")
  let blank := isBlankLine cur
  let baseLine :=
    if blank then
      (((List.range pos.line).reverse.findSome? fun i =>
        let l := strip (lines.getD i "")
        if isBlankLine l then none else some l)).getD cur
    else cur
  let lead := (baseLine.takeWhile fun c => c == ' ' || c == '\t').copy
  let afterLead := (baseLine.drop lead.length).copy
  -- `· tac` — align the body of the focus block, not the bullet
  let bulletPad :=
    if afterLead.startsWith "·" || afterLead.startsWith "." then
      "".pushn ' ' (1 + ((afterLead.drop 1).takeWhile (· == ' ')).copy.length)
    else ""
  let indent := lead ++ bulletPad
  let atCol := fun (c : Nat) => ({ line := pos.line, character := c } : Lsp.Position)
  if blank then
    -- replace the blank line's whitespace with the tactic itself
    (⟨atCol 0, atCol (utf16Len cur)⟩, fun t => indent ++ t)
  else if pos.character ≤ utf16Len lead then
    -- the state *before* this line's tactic: the new one belongs above it
    (⟨atCol (utf16Len lead), atCol (utf16Len lead)⟩, fun t => t ++ "\n" ++ indent)
  else
    (⟨atCol (utf16Len cur), atCol (utf16Len cur)⟩, fun t => "\n" ++ indent ++ t)

/-- Is the cursor inside a block comment?  Inserting there would put the tactic
inside the comment, i.e. the click would silently do nothing — so the panel
shows the steps without links instead.  (Nesting-aware; line comments cannot
contain the cursor's insertion point in a way that matters, since a tactic on
the following line is still valid.) -/
private def commentDepth : List Char → Nat → Nat
  | '/' :: '-' :: rest, d => commentDepth rest (d + 1)
  | '-' :: '/' :: rest, d => commentDepth rest (d - 1)
  | _ :: rest, d => commentDepth rest d
  | [], d => d

private def insideBlockComment (source : String) (pos : Lsp.Position) : Bool :=
  let upToCursor := String.intercalate "\n" ((source.splitOn "\n").take (pos.line + 1))
  commentDepth upToCursor.toList 0 > 0

/-- One step entry: the tactic that selects the move — a clickable link that
inserts it when the cursor is somewhere a tactic can go — and its description. -/
private def stepItem (doc : Server.DocumentMeta) (insertAt : Lsp.Range)
    (format : String → String) (linkable : Bool) (t d : String) : ProofWidgets.Html :=
  let descr := ProofWidgets.Html.element "span" #[("className", "gray")] #[.text s!" — {d}"]
  if t.isEmpty then
    .element "li" #[] #[
      .element "span" #[("className", "silver")]
        #[.text "(unnamed — bare `chase` applies it when first)"],
      descr]
  else if linkable then
    .element "li" #[] #[
      ProofWidgets.Html.ofComponent MakeEditLink
        { (MakeEditLinkProps.ofReplaceRange doc insertAt (format t)) with
          title? := some s!"insert `{t}`" }
        #[.element "code" #[] #[.element "b" #[] #[.text t]]],
      descr]
  else
    .element "li" #[] #[.element "code" #[] #[.element "b" #[] #[.text t]], descr]

@[server_rpc_method]
def TamarinPanel.rpc (props : TamarinPanelProps) : RequestM (RequestTask ProofWidgets.Html) :=
  RequestM.asTask do
    let doc ← RequestM.readDoc
    match ← renderGoal? props.goals with
    | none =>
        return .element "span" #[("className", "gray")]
          #[.text "no refutation goal here — enter one with `refute_enter`"]
    | some (.error msg) =>
        return .element "details" #[("open", true)] #[
          .element "summary" #[("className", "mv2 pointer")]
            #[.text "Tamarin graph — could not render this goal"],
          .element "pre" #[("className", "ml1")] #[.text msg]]
    | some (.ok (svg, steps)) =>
      let (insertAt, format) := insertionFor doc.meta.text.source props.pos
      -- inside a block comment an inserted tactic would land in the comment:
      -- show the steps, but do not pretend they are clickable
      let linkable := !insideBlockComment doc.meta.text.source props.pos
      let stepItems := steps.toArray.map fun (t, d) =>
        stepItem doc.meta insertAt format linkable t d
      -- the panel describes the MAIN goal; say so when siblings are waiting, so
      -- "closes this goal" is never read as "finishes this branch"
      let scope :=
        if props.goals.size ≤ 1 then "" else s!" (goal 1 of {props.goals.size})"
      let header :=
        if steps.isEmpty then s!"Tamarin graph{scope} — no applicable steps (stuck)"
        else s!"Tamarin graph{scope} — {steps.length} applicable steps"
      return .element "details" #[("open", true)] #[
        .element "summary" #[("className", "mv2 pointer")] #[.text header],
        .element "div" #[("className", "ml1")] #[
          .element "div"
            #[("dangerouslySetInnerHTML", Json.mkObj [("__html", Json.str svg)])] #[],
          .element "div" #[("className", "mt2")] #[
            .element "b" #[] #[.text "Applicable steps"],
            .element "span" #[("className", "gray")]
              #[.text " (bare `chase` applies the first; click to insert)"],
            .element "ol" #[] stepItems]]]

@[widget_module]
def TamarinPanel : Component TamarinPanelProps :=
  mk_rpc_widget% TamarinPanel.rpc

end Panel

/-- `tamarin_panel` — show the Tamarin-style graph panel for every goal from here
on (`show_panel_widgets [local TamarinPanel]`), and what each step tactic simplified
(`trace.tamalean.step`).  Put it once at the top of a file and every refutation goal in it
displays the dependency graph plus clickable applicable steps, with no tactic calls in the proof
scripts. -/
elab "tamarin_panel" : command => do
  Lean.Elab.Command.elabCommand
    (← `(show_panel_widgets [local Tamalean.Engine.Refutation.Interactive.TamarinPanel]))
  Lean.Elab.Command.elabCommand (← `(set_option trace.tamalean.step true))

/-- `visualize` — show the Tamarin-style panel (dependency graph + clickable
applicable steps) for the current goal, anchored at this tactic.  It is the
one-shot form of `tamarin_panel`, which shows the same panel for every goal
without any tactic call.  A plain-text rendering is logged alongside, so the
picture is also available outside the interactive infoview.  Display only: the
goal is left untouched. -/
def visualizeCore (usingStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, _dt, ctx) ← parseInteractiveGoal g
    guardClosed "visualize" "context" ctx
    guardClosed "visualize" "registry" registry
    let using? ← elabUsing sig usingStx?
    if let some U := using? then guardClosed "visualize" "graph-source list" U
    -- the live panel: rendered by the language server, links and all.  Skip it
    -- when `tamarin_panel` already shows the same panel for every goal, so the
    -- two forms never stack up in the infoview.
    let alreadyShown := (← Lean.Widget.evalPanelWidgets).any
      (·.javascriptHash == TamarinPanel.javascriptHash)
    unless alreadyShown do
      Lean.Widget.savePanelWidgetInfo TamarinPanel.javascriptHash (pure (Json.mkObj []))
        (← getRef)
    -- the static rendering, for plain message views (CI logs, `#print`-style output)
    let (txt, svg) ←
      evalStringPair (← mkAppM ``Visualize.renderPanel #[registry,
        (← stepData "visualize" registry using?).D, ctx])
    -- debugging hook: dump the SVG next to the infoview rendering (best-effort)
    if let some path ← IO.getEnv "TAMALEAN_VIZ_DUMP" then
      try IO.FS.writeFile path svg
      catch e => logWarning m!"visualize: could not dump SVG to {path}: {e.toMessageData}"
    let html : ProofWidgets.Html := .element "div"
      #[("dangerouslySetInnerHTML", Json.mkObj [("__html", Json.str svg)])] #[]
    logInfo (← MessageData.ofHtml html txt)

/-- `visualize [using S]` — the Tamarin-style panel (dependency graph and applicable steps)
for the current leaf, anchored at this tactic. -/
syntax (name := visualizeStx) "visualize" (" using " term)? : tactic

elab_rules : tactic
  | `(tactic| visualize $[using $srcs]?) => visualizeCore (srcs.map (·.raw))

-- `visualize` is display-only by design (see `steps?` on Mathlib's unused-tactic linter).

end Tamalean.Engine.Refutation.Interactive
