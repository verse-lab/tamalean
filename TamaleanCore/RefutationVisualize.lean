import TamaleanCore.RefutationInteractive
import ProofWidgets.Component.HtmlDisplay

/-!
# `visualize` — a Tamarin-style picture of the current refutation context

`visualize` renders the interactive goal's constraint context the way Tamarin's
GUI renders a (partial) dependency graph: one box per **rule instance** (title
band with the rule name, premise cells above, produced state/facts below,
actions inside), and an arrow per **direct happens-before** edge (`#a < #b`),
labelled with the facts the earlier step supplies.  Slots identified by an
equality constraint (`#a = #b`) are merged into a single box, exactly as
Tamarin displays one node per rule instance.

The picture is emitted as an interactive-infoview widget (SVG via ProofWidgets'
`HtmlDisplay`) with a plain-text rendering as fallback, so it also degrades to
something readable in `#print`-style plain message views.

Everything here is *display only*: the tactic never changes the goal and trusts
nothing — it merely evaluates a computable rendering function on the reflected
context (compiled, via the same `evalExpr` bridge as `check?`'s outcome
messages).
-/

namespace TamaleanCore.Refutation.Interactive.Visualize

open TamaleanCore TamaleanCore.Refutation TamaleanCore.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The computable graph model -/

/-- One Tamarin-style node: an equality-merged class of time slots, with
everything the context knows about it. -/
structure Node where
  /-- The merged slot ids, ascending; the head is the representative. -/
  slots : List Nat := []
  /-- Rule names pinned by `ruleAt` (normally zero or one). -/
  rules : List String := []
  /-- Head symbols of the pinned rules' conclusions (for edge labelling). -/
  conclHeads : List String := []
  /-- Instantiated premises consumed here (`premiseAt` / `frPremise`). -/
  premises : List String := []
  /-- Observed actions at this slot. -/
  actions : List String := []
  /-- Facts in the state at this slot (`factInState`) beyond the premise view. -/
  facts : List String := []
  deriving Repr, Inhabited

/-- The rendered graph: nodes in happens-before layers plus labelled edges and
global notes (side conditions, `≠`, quantified formulas). -/
structure Graph where
  /-- Topological layers of node representatives, producers first. -/
  layers : List (List Nat) := []
  nodes : List Node := []
  /-- `(src, dst, labels)` — a direct `#src < #dst` edge with transported facts. -/
  edges : List (Nat × Nat × List String) := []
  notes : List String := []
  deriving Repr, Inhabited

/-! ## Collection -/

private def renderAtom : Bool → FormulaAtom Sig → String
  | pos, .action A i => s!"{if pos then "" else "¬"}{A} @ #{i.val}"
  | pos, .tLt i j => s!"#{i.val} {if pos then "<" else "≮"} #{j.val}"
  | pos, .tEq i j => s!"#{i.val} {if pos then "=" else "≠"} #{j.val}"
  | pos, .mEq a b => s!"{a} {if pos then "=" else "≠"} {b}"

private def renderFormula : NNFFormula Sig → String
  | .tt => "⊤"
  | .ff => "⊥"
  | .atom pos a => renderAtom pos a
  | .and f g => s!"({renderFormula f} ∧ {renderFormula g})"
  | .or f g => s!"({renderFormula f} ∨ {renderFormula g})"
  | .allM _ x f => s!"(∀?{x.val}. {renderFormula f})"
  | .exM _ x f => s!"(∃?{x.val}. {renderFormula f})"
  | .allT i f => s!"(∀#{i.val}. {renderFormula f})"
  | .exT i f => s!"(∃#{i.val}. {renderFormula f})"

/-- The head symbol of a rendered fact/action, e.g. `"Psk"` from `"Psk(?1, ?0)"`. -/
private def headOfStr (s : String) : String := s.takeWhile (· != '(')

private structure Raw where
  ruleAts : List (Nat × String × List String) := []
  prems : List (Nat × String) := []
  facts : List (Nat × String) := []
  acts : List (Nat × String) := []
  lts : List (Nat × Nat) := []
  eqs : List (Nat × Nat) := []
  nes : List (Nat × Nat) := []
  notes : List String := []

private def collect : Ctx Sig → Raw
  | [] => {}
  | c :: rest =>
    let r := collect rest
    match c with
    | .ruleAt R s =>
      let heads := R.rule.conclusions.map fun c => headOfStr (toString c)
      { r with ruleAts := (s.val, R.rule.name, heads) :: r.ruleAts }
    | .premiseAt F s => { r with prems := (s.val, toString F) :: r.prems }
    | .frPremise n s => { r with prems := (s.val, s!"Fr({n})") :: r.prems }
    | .factInState F s => { r with facts := (s.val, toString F) :: r.facts }
    | .termCondition c => { r with notes := toString c :: r.notes }
    | .formula (.atom true (.action A s)) => { r with acts := (s.val, toString A) :: r.acts }
    | .formula (.atom true (.tLt a b)) => { r with lts := (a.val, b.val) :: r.lts }
    | .formula (.atom true (.tEq a b)) => { r with eqs := (a.val, b.val) :: r.eqs }
    | .formula (.atom false (.tEq a b)) => { r with nes := (a.val, b.val) :: r.nes }
    | .formula f => { r with notes := renderFormula f :: r.notes }

/-! ## Equality classes, edges, layers -/

/-- Merge slots into `=`-classes (small contexts: quadratic union is fine). -/
private def groupsOf (slots : List Nat) (eqs : List (Nat × Nat)) : List (List Nat) :=
  let init := slots.eraseDups.map ([·])
  eqs.foldl (init := init) fun gs (a, b) =>
    let ga := (gs.find? (·.contains a)).getD [a]
    let gb := (gs.find? (·.contains b)).getD [b]
    if ga == gb then gs
    else (ga ++ gb) :: gs.filter (fun g => g != ga && g != gb)

private def repOf (gs : List (List Nat)) (s : Nat) : Nat :=
  match gs.find? (·.contains s) with
  | some [] | none => s
  | some (x :: xs) => xs.foldl Nat.min x

private def lookupAll (xs : List (Nat × String)) (g : List Nat) : List String :=
  ((xs.filter (fun p => g.contains p.1)).map (·.2)).eraseDups

/-- Kahn layering over the happens-before edges, producers first.  Fuelled by
the node count; on a (semantically impossible) cycle the remainder becomes one
final layer. -/
private def layersOf : Nat → List Nat → List (Nat × Nat) → List (List Nat)
  | 0, rem, _ => if rem.isEmpty then [] else [rem]
  | fuel + 1, rem, es =>
    if rem.isEmpty then []
    else
      let ready := rem.filter fun n => !es.any (fun e => e.2 == n && rem.contains e.1)
      if ready.isEmpty then [rem]
      else
        ready.mergeSort (fun a b => a ≤ b) ::
          layersOf fuel (rem.filter (fun n => !ready.contains n))
            (es.filter (fun e => !ready.contains e.1))

/-- Build the Tamarin-style graph from a constraint context. -/
def buildGraph (ctx : Ctx Sig) : Graph :=
  let r := collect ctx
  let slots :=
    (r.ruleAts.map (·.1)) ++ (r.prems.map (·.1)) ++ (r.facts.map (·.1)) ++
    (r.acts.map (·.1)) ++ r.lts.map (·.1) ++ r.lts.map (·.2) ++
    r.eqs.map (·.1) ++ r.eqs.map (·.2) ++ r.nes.map (·.1) ++ r.nes.map (·.2)
  let gs := groupsOf slots.eraseDups r.eqs
  let nodes := gs.map fun g =>
    let prems := lookupAll r.prems g
    let facts := lookupAll r.facts g
    let ras := r.ruleAts.filter (fun p => g.contains p.1)
    { slots := g.mergeSort (fun a b => Nat.ble a b)
      rules := (ras.map (·.2.1)).eraseDups
      conclHeads := (ras.flatMap (·.2.2)).eraseDups
      premises := prems
      actions := lookupAll r.acts g
      -- the premise view usually re-lists the in-state fact; show only the rest
      facts := facts.filter (fun f => !prems.contains f) : Node }
  let reps := nodes.map fun n => (n.slots.headD 0)
  let edgePairs := (r.lts.map fun (a, b) => (repOf gs a, repOf gs b)).eraseDups
    |>.filter fun (a, b) => a != b
  -- label an edge with what the destination consumes, narrowed to facts the
  -- source rule can actually conclude (by head symbol; a pinned rule with no
  -- conclusions narrows to nothing, only an *undetermined* source keeps all).
  -- A fact claimable by several in-edges is a heuristic guess — mark it `?`.
  let claimed := fun (a : Nat) (b : Nat) =>
    let src := ((nodes.find? fun n => n.slots.headD 0 == a).getD {})
    let dst := ((nodes.find? fun n => n.slots.headD 0 == b).getD {})
    let incoming := (dst.premises ++ dst.facts).eraseDups
    if src.rules.isEmpty then incoming
    else incoming.filter fun f => src.conclHeads.contains (headOfStr f)
  let edges := edgePairs.map fun (a, b) =>
    let rivals := edgePairs.filter fun (a', b') => b' == b && a' != a
    let labels := (claimed a b).map fun f =>
      if rivals.any fun (a', b') => (claimed a' b').contains f then f ++ " ?" else f
    (a, b, labels)
  let neNotes := (r.nes.map fun (a, b) =>
    s!"#{repOf gs a} ≠ #{repOf gs b}").eraseDups
  -- drop a formula note when a *parenthesized* sub-formula of it is its own
  -- note (renderFormula parenthesizes every compound, so `(A ∧ B)` is dropped
  -- next to its conjunct notes; atoms never subsume — `¬A @ #1` cannot
  -- accidentally swallow `¬A @ #12`)
  let baseNotes := r.notes.eraseDups
  let notes := baseNotes.filter fun n =>
    !baseNotes.any fun m =>
      m != n && m.startsWith "(" && m.endsWith ")" && (n.splitOn m).length > 1
  { layers := layersOf reps.length reps (edgePairs)
    nodes := nodes
    edges := edges
    notes := notes ++ neNotes }

/-! ## Text rendering (the widget's plain fallback) -/

private def nodeAt (g : Graph) (rep : Nat) : Node :=
  (g.nodes.find? (fun n => n.slots.headD 0 == rep)).getD {}

private def slotsLabel (n : Node) : String :=
  String.intercalate " = " (n.slots.map (s!"#{·}"))

/-- A rule-less node with actions is an action node (Tamarin's lemma/adversary
nodes) and shows the actions as its title. -/
private def titleOf (n : Node) : String :=
  match n.rules with
  | [] => if n.actions.isEmpty then "?" else String.intercalate "  " n.actions
  | rs => String.intercalate " = " rs

/-- Show the separate action row only for proper rule instances. -/
private def rowActions (n : Node) : List String :=
  if n.rules.isEmpty then [] else n.actions

/-- The plain-text rendering: nodes in happens-before order with their
outgoing edges, then the global notes. -/
def renderText (g : Graph) : String := Id.run do
  let mut out := "── constraint graph (happens-before order) ──\n"
  for layer in g.layers do
    for rep in layer do
      let n := nodeAt g rep
      out := out ++ s!"■ {slotsLabel n}  {titleOf n}\n"
      unless n.premises.isEmpty do
        out := out ++ s!"    consumes: {String.intercalate ", " n.premises}\n"
      unless (rowActions n).isEmpty do
        out := out ++ s!"    actions:  {String.intercalate ", " n.actions}\n"
      unless n.facts.isEmpty do
        out := out ++ s!"    in state: {String.intercalate ", " n.facts}\n"
      for (a, b, labels) in g.edges do
        if a == rep then
          let lab := if labels.isEmpty then "" else s!"  [{String.intercalate ", " labels}]"
          out := out ++ s!"    ⤷ before #{b}{lab}\n"
  unless g.notes.isEmpty do
    out := out ++ s!"constraints: {String.intercalate "; " g.notes}\n"
  return out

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
fact labels, notes and the applicable-steps list at the bottom. -/
def renderSvg (g : Graph) (steps : List (String × String)) : String := Id.run do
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
  let canvasW := Nat.max (Nat.max (maxW + 60) (stepsWidth steps)) (Nat.max notesW edgeLabelW)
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
  let (stepsBlock, y') := stepsSvg y steps
  y := y'
  let canvasH := y + 10
  return (
    s!"<svg xmlns='http://www.w3.org/2000/svg' width='{canvasW}' height='{canvasH}' viewBox='0 0 {canvasW} {canvasH}' font-family='ui-monospace,SFMono-Regular,Menlo,monospace'>" ++
    "<defs><marker id='arr' markerWidth='9' markerHeight='9' refX='7' refY='4' orient='auto'><path d='M0,0 L8,4 L0,8 z' fill='#4a4a4a'/></marker></defs>" ++
    s!"<rect x='0' y='0' width='{canvasW}' height='{canvasH}' fill='#fafbfd' stroke='#d5d9e0'/>" ++
    body ++ edgeSvg ++ noteSvg ++ stepsBlock ++ "</svg>")

/-! ## Applicable steps (Tamarin's proof-method list)

`Search.acceptedMoves` is already Tamarin's "applicable proof methods" list in
automation order — bare `chase` and the synthesizer always apply its head.  Here
each accepted move is rendered back into the *named tactic* that selects exactly
it (`chase Psk 2`, `origin secret`, `collide 7`, …), replicating the candidate
enumeration and 1-based indexing of `pickMatch`, so the printed text can be
pasted (or clicked, via `steps?`) verbatim. -/

/-- Candidate facts for `chase <head>` with their rendered heads, in context
order — mirrors `ctxFactsNamed` (case-insensitive head match). -/
private def factCandidates (ctx : Ctx Sig) (head : String) :
    List (String × GFactPattern Sig) :=
  ctx.filterMap fun
    | .factInState F _ =>
        let h := headOfStr (toString F)
        if h.toLower == head.toLower then some (h, F) else none
    | _ => none

/-- Candidate observed actions for `origin <head>`, in context order. -/
private def actionCandidates (ctx : Ctx Sig) (head : String) :
    List (String × GActionPattern Sig) :=
  ctx.filterMap fun
    | .formula (.atom true (.action A _)) =>
        let h := headOfStr (toString A)
        if h.toLower == head.toLower then some (h, A) else none
    | _ => none

/-- Mirror `pickMatch`'s exact-cased precedence: when any candidate's head
matches `head` exactly, the index base narrows to those. -/
private def narrowExact [BEq α] (cands : List (String × α)) (head : String) : List α :=
  let exact := cands.filter (·.1 == head)
  ((if exact.isEmpty then cands else exact).map (·.2))

/-- The 1-based disambiguation index the named tactic needs (empty when the
name alone is unambiguous). -/
private def idxSuffix [BEq α] (cands : List α) (x : α) : String :=
  if cands.length ≤ 1 then ""
  else match cands.findIdx? (· == x) with
    | some i => s!" {i + 1}"
    | none => ""

private def branchSuffix (cs : List (Ctx Sig)) : String :=
  match cs.length with
  | 0 => " — closes the goal"
  | 1 => ""
  | n => s!" — {n} cases"

/-- Render one accepted move as `(tactic text, description)`.  The tactic text
is empty when no named tactic selects the move individually (it is then the
head move for bare `chase`, or swept by `saturate`). -/
private def renderStep (ctx : Ctx Sig) : Reduction Sig × List (Ctx Sig) → String × String
  | (.producer F, cs) =>
      let head := headOfStr (toString F)
      (s!"chase {head}{idxSuffix (narrowExact (factCandidates ctx head) head) F}",
       s!"case-split the sources of {F}{branchSuffix cs}")
  | (.actionOrigin A, cs) =>
      let head := headOfStr (toString A)
      (s!"origin {head}{idxSuffix (narrowExact (actionCandidates ctx head) head) A}",
       s!"the step that emitted {A}{branchSuffix cs}")
  | (.freshUnique n, cs) =>
      (match n with
        | .metaVar id => s!"collide {id.val}"
        | _ => "",
       s!"the two consumers of Fr({n}) coincide{branchSuffix cs}")
  | (.consumes A L _, cs) => ("", s!"{A} consumes {L} from the state{branchSuffix cs}")
  | (.openExistsAction phi, cs) =>
      ("", s!"open the witness of {renderFormula phi}{branchSuffix cs}")
  | (.decomposeFormula phi, cs) =>
      ("", s!"decompose {renderFormula phi}{branchSuffix cs}")
  | (.stepActionEq A B, cs) =>
      ("", s!"equate the step actions {A} and {B}{branchSuffix cs}")
  | (.rewriteObserved A src dst, cs) =>
      ("", s!"rewrite {A} along {src} = {dst}{branchSuffix cs}")
  | (.decomposeTermEq l r, cs) =>
      ("", s!"split the equation {l} = {r}{branchSuffix cs}")
  | (.openExistsFormula phi, cs) =>
      ("", s!"open {renderFormula phi}{branchSuffix cs}")
  | (.chainUnique A n _ _, cs) =>
      ("", s!"collide two {A} through the linear lineage down to Fr({n}){branchSuffix cs}")

/-- Tamarin's applicable-steps list at `ctx`: every accepted move, in the order
the automation tries them.  The head entry is what bare `chase` (and the
synthesizer) would apply; unnamed head moves are labelled `chase` itself. -/
def nextSteps (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) : List (String × String) :=
  match (Search.acceptedMoves registry refs ctx {}).map (renderStep ctx) with
  | [] => []
  | (t, d) :: rest => (if t.isEmpty then "chase" else t, d) :: rest

private def renderStepsText (steps : List (String × String)) : String := Id.run do
  if steps.isEmpty then
    return "no applicable steps — the search is stuck here\n"
  let mut out := "applicable steps (bare `chase` applies the first):\n"
  let mut i : Nat := 1
  for (t, d) in steps do
    let tt := if t.isEmpty then "(unnamed — bare `chase` applies it when first)" else t
    out := out ++ s!"  {i}. {tt} — {d}\n"
    i := i + 1
  return out

/-- The full Tamarin-style panel for a context: dependency graph plus the
applicable-steps list, as `(plain text, SVG)`. -/
def renderPanel (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) : String × String :=
  let g := buildGraph ctx
  let steps := nextSteps registry refs ctx
  (renderText g ++ renderStepsText steps, renderSvg g steps)

end TamaleanCore.Refutation.Interactive.Visualize

/-! ## The tactic -/

namespace TamaleanCore.Refutation.Interactive

open Lean Lean.Meta Lean.Elab.Tactic

private unsafe def evalStringPairImpl (e : Expr) : MetaM (String × String) := do
  evalExpr (String × String) (← mkAppM ``Prod #[mkConst ``String, mkConst ``String]) e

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

/-- `visualize` — display the current interactive refutation context as a
Tamarin-style panel in the infoview: a dependency graph (one box per
equality-merged rule instance, arrows for direct happens-before edges labelled
with the facts they transport, global constraints as notes) followed by the
applicable-steps list (`steps?` makes the same list clickable).  Display only:
the goal is left untouched. -/
def visualizeCore (refsStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (_sig, registry, _dt, ctx) ← parseInteractiveGoal g
    guardClosed "visualize" "context" ctx
    guardClosed "visualize" "registry" registry
    let refsExpr ← elabRefs registry refsStx?
    guardClosed "visualize" "source-refinement list" refsExpr
    let (txt, svg) ←
      evalStringPair (← mkAppM ``Visualize.renderPanel #[registry, refsExpr, ctx])
    -- debugging hook: dump the SVG next to the infoview rendering (best-effort)
    if let some path ← IO.getEnv "TAMALEAN_VIZ_DUMP" then
      try IO.FS.writeFile path svg
      catch e => logWarning m!"visualize: could not dump SVG to {path}: {e.toMessageData}"
    let html : ProofWidgets.Html := .element "div"
      #[("dangerouslySetInnerHTML", Json.mkObj [("__html", Json.str svg)])] #[]
    logInfo (← MessageData.ofHtml html txt)

elab (name := visualizeStx) "visualize" : tactic => visualizeCore none
elab "visualize " "using " refsStx:term : tactic => visualizeCore (some refsStx.raw)

private unsafe def evalStepsImpl (e : Expr) : MetaM (List (String × String)) := do
  let strTy := mkConst ``String
  evalExpr (List (String × String))
    (← mkAppM ``List #[← mkAppM ``Prod #[strTy, strTy]]) e

@[implemented_by evalStepsImpl]
private def evalSteps (_e : Expr) : MetaM (List (String × String)) :=
  return []

/-- `steps?` — Tamarin's applicable-proof-methods list for the current context:
every accepted move, in the order the automation tries them (bare `chase`
applies the first).  Each named step is offered as a clickable "try this"
suggestion that replaces the `steps?` call; unnamed entries are the ones a
bare `chase` (head position) or `saturate` performs. -/
def stepsCore (refsStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (_sig, registry, _dt, ctx) ← parseInteractiveGoal g
    guardClosed "steps?" "context" ctx
    guardClosed "steps?" "registry" registry
    let refsExpr ← elabRefs registry refsStx?
    guardClosed "steps?" "source-refinement list" refsExpr
    -- suggestions must run under the refs this listing was computed with:
    -- carry an explicit `using` clause along when one was given
    let usingSuffix :=
      match refsStx? >>= fun s => s.reprint with
      | some s => s!" using {s.trim}"
      | none => ""
    let steps ← evalSteps (← mkAppM ``Visualize.nextSteps #[registry, refsExpr, ctx])
    if steps.isEmpty then
      logInfo "no applicable steps — the search is stuck here; inspect the context \
        with `visualize`, or realize the leaf (`realize!`) and close it by hand"
      return
    let mut lines := #[m!"applicable steps (bare `chase` applies the first):"]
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

elab (name := stepsStx) "steps?" : tactic => stepsCore none
elab "steps?" " using " refsStx:term : tactic => stepsCore (some refsStx.raw)

-- `visualize`/`steps?` are display-only by design; don't flag them as unused.
#allow_unused_tactic! TamaleanCore.Refutation.Interactive.visualizeStx
#allow_unused_tactic! TamaleanCore.Refutation.Interactive.stepsStx

end TamaleanCore.Refutation.Interactive
