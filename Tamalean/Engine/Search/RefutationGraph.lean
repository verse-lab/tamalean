import Tamalean.Engine.Proof.Checker.RefutationChecker

/-!
# The graph model of a refutation context, and its text rendering

A constraint context is drawn the way Tamarin's GUI draws a (partial) dependency graph: one node
per **rule instance** (its rule, the premises it consumes, its actions, the facts in the state
at it), and an edge per **direct happens-before** constraint (`#a < #b`), labelled with the facts
the earlier step supplies.  Slots identified by an equality constraint (`#a = #b`) are one node,
as Tamarin shows one node per rule instance.  A reduction is rendered as the tactic that selects
it and a description (`stepText`).

A context is read through its expansion (`Ctx.expand`), as the search reads it: a node
(`Constraint.node`) is drawn from its loose record, its rule, its premises and the facts in the
state at it, and from its actions and side conditions, which stand next to it.

This is the part of the visualizer (`RefutationVisualize`) that needs no widgets, in a namespace
of its own: the visualizer draws the same graph as SVG and lists the applicable steps with it,
and the search's dead-end reports (`SearchGoals`) print the leaf a failed search stopped at with
it.  Every rendering takes a `Printer`, how it prints term patterns: the visualizer's is
`toString`, a dead end's resolves them through the leaf's definitions and marks their sorts.
Display only: nothing here is trusted.
-/

namespace Tamalean.Core.Refutation.Graph

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Printing -/

/-- How a rendering prints term patterns.  Facts, actions and formulas are printed as their
`toString` prints them, with `pat` for the terms in them. -/
structure Printer (Sig : GProtocolSignature) where
  pat : Sig.GTermPattern → String

namespace Printer

/-- `toString`: the visualizer's printer. -/
def plain : Printer Sig := ⟨toString⟩

variable (pr : Printer Sig)

/-- Terms separated by commas. -/
def pats (ps : List Sig.GTermPattern) : String := String.intercalate ", " (ps.map pr.pat)

/-- A fact, as `GFactPattern.toString` prints it. -/
def fact : GFactPattern Sig → String
  | .In t => s!"In({pr.pat t})"
  | .Out t => s!"Out({pr.pat t})"
  | .Fr t => s!"Fr({pr.pat t})"
  | .KD t => s!"KD({pr.pat t})"
  | .KU t => s!"KU({pr.pat t})"
  | .ProtoFact s args => s!"{Sig.factName s}({pr.pats args})"

/-- An action, as `GActionPattern.toString` prints it. -/
def act : GActionPattern Sig → String
  | .Fresh t => s!"FreshBuiltin({pr.pat t})"
  | .K t => s!"K({pr.pat t})"
  | .KU t => s!"KU({pr.pat t})"
  | .ProtoAction a args => s!"{Sig.actionName a}({pr.pats args})"

/-- A side condition, as `GTermCondition.toString` prints it. -/
def cond : GTermCondition Sig.toGTermSignature → String
  | .isFresh t => s!"isFresh({pr.pat t})"
  | .isConst t => s!"isConst({pr.pat t})"

/-- A signed atom. -/
def atom : Bool → FormulaAtom Sig → String
  | pos, .action A i => s!"{if pos then "" else "¬"}{pr.act A} @ #{i.val}"
  | pos, .tLt i j => s!"#{i.val} {if pos then "<" else "≮"} #{j.val}"
  | pos, .tEq i j => s!"#{i.val} {if pos then "=" else "≠"} #{j.val}"
  | pos, .mEq a b => s!"{pr.pat a} {if pos then "=" else "≠"} {pr.pat b}"

/-- A formula, every compound parenthesized. -/
def formula : NNFFormula Sig → String
  | .tt => "⊤"
  | .ff => "⊥"
  | .atom pos a => pr.atom pos a
  | .and f g => s!"({formula f} ∧ {formula g})"
  | .or f g => s!"({formula f} ∨ {formula g})"
  | .allM _ x f => s!"(∀?{x.val}. {formula f})"
  | .exM _ x f => s!"(∃?{x.val}. {formula f})"
  | .allT i f => s!"(∀#{i.val}. {formula f})"
  | .exT i f => s!"(∃#{i.val}. {formula f})"

end Printer

/-- A formula, printed plainly. -/
def renderFormula (φ : NNFFormula Sig) : String := Printer.plain.formula φ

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
  /-- Conclusions recorded at a slot without a rule: the steps a source case records
  (`FactSourceCase.concluded`). -/
  concluded : List String := []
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

/-- The head symbol of a rendered fact/action, e.g. `"Psk"` from `"Psk(?1, ?0)"`. -/
def headOfStr (s : String) : String := (s.takeWhile (· != '(')).copy

private structure Raw where
  ruleAts : List (Nat × String × List String) := []
  prems : List (Nat × String) := []
  facts : List (Nat × String) := []
  concls : List (Nat × String) := []
  acts : List (Nat × String) := []
  lts : List (Nat × Nat) := []
  eqs : List (Nat × Nat) := []
  nes : List (Nat × Nat) := []
  notes : List String := []

private def collect (pr : Printer Sig) : Ctx Sig → Raw
  | [] => {}
  | c :: rest =>
    let r := collect pr rest
    match c with
    | .ruleAt R s =>
      let heads := R.rule.conclusions.map fun c => headOfStr (toString c)
      { r with ruleAts := (s.val, R.rule.name, heads) :: r.ruleAts }
    | .premiseAt F s => { r with prems := (s.val, pr.fact F) :: r.prems }
    | .frPremise n s => { r with prems := (s.val, s!"Fr({pr.pat n})") :: r.prems }
    | .factInState F s => { r with facts := (s.val, pr.fact F) :: r.facts }
    | .termCondition c => { r with notes := pr.cond c :: r.notes }
    -- a step's conclusions are drawn from its rule; at a slot without one, they are the steps a
    -- source case records, drawn as such
    | .conclusionAt F s => { r with concls := (s.val, pr.fact F) :: r.concls }
    -- a chain is a path whose inner steps are not in the context: a note, as Tamarin prints it
    | .kdChain t c u s =>
      { r with notes :=
          s!"KD({pr.pat t}) @ #{c.val} ~~> KD({pr.pat u}) before #{s.val}" :: r.notes }
    -- a node: none reaches here, `buildGraphWith` reads the context's expansion, in which a
    -- node is its loose record
    | .node _ _ => r
    -- an edge: its ordering follows it in the expansion, which draws it
    | .edge _ _ _ _ => r
    -- a chain between two positions: a note, as Tamarin prints it; its ordering follows it in
    -- the expansion
    | .chain s k t l =>
      { r with notes := s!"(#{s.val}, {k}) ~~> (#{t.val}, {l})" :: r.notes }
    -- the normal-form condition: a note
    | .irreducible p => { r with notes := s!"irreducible {pr.pat p}" :: r.notes }
    | .formula (.atom true (.action A s)) => { r with acts := (s.val, pr.act A) :: r.acts }
    | .formula (.atom true (.tLt a b)) => { r with lts := (a.val, b.val) :: r.lts }
    | .formula (.atom true (.tEq a b)) => { r with eqs := (a.val, b.val) :: r.eqs }
    | .formula (.atom false (.tEq a b)) => { r with nes := (a.val, b.val) :: r.nes }
    | .formula f => { r with notes := pr.formula f :: r.notes }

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

/-- Build the Tamarin-style graph from a constraint context, printing terms with `pr`.  The
context is read through its expansion (`Ctx.expand`). -/
def buildGraphWith (pr : Printer Sig) (ctx : Ctx Sig) : Graph :=
  let r := collect pr ctx.expand
  let slots :=
    (r.ruleAts.map (·.1)) ++ (r.prems.map (·.1)) ++ (r.facts.map (·.1)) ++
    (r.concls.map (·.1)) ++ (r.acts.map (·.1)) ++ r.lts.map (·.1) ++ r.lts.map (·.2) ++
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
      facts := facts.filter (fun f => !prems.contains f)
      concluded := if ras.isEmpty then lookupAll r.concls g else [] : Node }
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
  -- note (the printer parenthesizes every compound, so `(A ∧ B)` is dropped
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

/-- Build the Tamarin-style graph from a constraint context. -/
def buildGraph (ctx : Ctx Sig) : Graph := buildGraphWith .plain ctx

/-! ## Text rendering -/

/-- The node whose representative slot is `rep`. -/
def nodeAt (g : Graph) (rep : Nat) : Node :=
  (g.nodes.find? (fun n => n.slots.headD 0 == rep)).getD {}

/-- A node's slots, `#a = #b`. -/
def slotsLabel (n : Node) : String :=
  String.intercalate " = " (n.slots.map (s!"#{·}"))

/-- A rule-less node with actions is an action node (Tamarin's lemma/adversary
nodes) and shows the actions as its title. -/
def titleOf (n : Node) : String :=
  match n.rules with
  | [] => if n.actions.isEmpty then "?" else String.intercalate "  " n.actions
  | rs => String.intercalate " = " rs

/-- Show the separate action row only for proper rule instances. -/
def rowActions (n : Node) : List String :=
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
      unless n.concluded.isEmpty do
        out := out ++ s!"    concludes: {String.intercalate ", " n.concluded}\n"
      for (a, b, labels) in g.edges do
        if a == rep then
          let lab := if labels.isEmpty then "" else s!"  [{String.intercalate ", " labels}]"
          out := out ++ s!"    ⤷ before #{b}{lab}\n"
  unless g.notes.isEmpty do
    out := out ++ s!"constraints: {String.intercalate "; " g.notes}\n"
  return out

/-! ## Rendering a reduction as the tactic that selects it

Each reduction is rendered back into the *named tactic* that selects exactly it (`chase Psk 2`,
`origin Secret`, `collide 7`, …), replicating the candidate enumeration and 1-based indexing of
`pickMatch`, so the printed text can be pasted verbatim. -/

/-- Spell a head as a Lean identifier: a name the parser cannot read as an
identifier (spaces, `.`, a leading digit — `Sig.factName` is an arbitrary
string) is `«…»`-quoted, exactly as `Name.mkSimple` round-trips it. -/
def identOf (s : String) : String :=
  let ok := fun (c : Char) => c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?'
  if s.isEmpty || s.front.isDigit || !s.all ok then "«" ++ s ++ "»" else s

/-- Candidate facts for `chase <head>`, in context order — mirrors `ctxFacts`
+ `pickMatch`, which select by the registry's own name, exactly.  Read through the context's
expansion (`Ctx.expand`), as the search and the step tactics read it. -/
private def factCandidates (ctx : Ctx Sig) (head : String) : List (GFactPattern Sig) :=
  ctx.expand.filterMap fun
    | .factInState F _ => if headOfStr (toString F) == head then some F else none
    | _ => none

/-- Candidate occurrences of facts for `chase <head> <n>`, in context order: `factCandidates`
with the slots. -/
private def occurrenceCandidates (ctx : Ctx Sig) (head : String) :
    List (GFactPattern Sig × TimeMetaId) :=
  ctx.expand.filterMap fun
    | .factInState F s => if headOfStr (toString F) == head then some (F, s) else none
    | _ => none

/-- Candidate observed actions for `origin <head>`, in context order. -/
private def actionCandidates (ctx : Ctx Sig) (head : String) : List (GActionPattern Sig) :=
  ctx.expand.filterMap fun
    | .formula (.atom true (.action A _)) =>
        if headOfStr (toString A) == head then some A else none
    | _ => none

/-- The observations whose action has the head `head`, with their slots, in the order the
`origin` tactic numbers them. -/
private def observationCandidates (ctx : Ctx Sig) (head : String) :
    List (GActionPattern Sig × TimeMetaId) :=
  ctx.expand.filterMap fun
    | .formula (.atom true (.action A s)) =>
        if headOfStr (toString A) == head then some (A, s) else none
    | _ => none

/-- The 1-based disambiguation index the named tactic needs (empty when the
name alone is unambiguous). -/
private def idxSuffix [BEq α] (cands : List α) (x : α) : String :=
  if cands.length ≤ 1 then ""
  else match cands.findIdx? (· == x) with
    | some i => s!" {i + 1}"
    | none => ""

/-- What a step with the successor cases `cs` does to the goal. -/
def branchSuffix {α : Type} (cs : List α) : String :=
  match cs.length with
  | 0 => " — closes this goal"
  | 1 => ""
  | n => s!" — splits this goal into {n}"

/-- Render the reduction `r` at `ctx` as `(tactic text, description)`, printing terms with
`pr`.  The tactic text is empty when no named tactic selects the move individually (it is then
the head move for bare `chase`, or swept by `saturate`). -/
def stepText (pr : Printer Sig) (ctx : Ctx Sig) : Reduction Sig → String × String
  | .producer F =>
      let head := headOfStr (toString F)
      (s!"chase {identOf head}{idxSuffix (factCandidates ctx head) F}",
       s!"case-split the sources of {pr.fact F}")
  | .actionOrigin A =>
      let head := headOfStr (toString A)
      (s!"origin {identOf head}{idxSuffix (actionCandidates ctx head) A}",
       s!"the step that emitted {pr.act A}")
  | .freshUnique n =>
      (match n with
        | .metaVar id => s!"collide {id.val}"
        | _ => "",
       s!"the two consumers of Fr({pr.pat n}) coincide")
  | .consumes A L _ => ("", s!"{pr.act A} consumes {pr.fact L} from the state")
  | .openExistsAction phi => ("", s!"open the witness of {pr.formula phi}")
  | .decomposeFormula phi => ("", s!"decompose {pr.formula phi}")
  | .stepActionEq A B => ("", s!"equate the step actions {pr.act A} and {pr.act B}")
  | .rewriteObserved A src dst =>
      ("", s!"rewrite {pr.act A} along {pr.pat src} = {pr.pat dst}")
  | .rewriteFact F src dst => ("", s!"rewrite {pr.fact F} along {pr.pat src} = {pr.pat dst}")
  | .decomposeTermEq l r => ("", s!"split the equation {pr.pat l} = {pr.pat r}")
  | .openExistsFormula phi => ("", s!"open {pr.formula phi}")
  | .chainUnique A n _ _ =>
      ("", s!"collide two {pr.act A} through the linear lineage down to Fr({pr.pat n})")
  | .actionOriginAt A slot => ("", s!"the step that emitted {pr.act A} at #{slot.val}")
  | .solveAction s A =>
      if ctx.any fun c => match c with | .node p _ => p == s | _ => false then
        ("", s!"{pr.act A} at #{s.val} is an action of the step there")
      else
        let head := headOfStr (toString A)
        (s!"origin {identOf head}{idxSuffix (observationCandidates ctx head) (A, s)}",
         s!"the step that emitted {pr.act A}")
  | .splitEq a b =>
      -- on an equation the context has, the split only restates (the search's collisions)
      if ctx.contains (Constraint.eqTerm (.metaVar a) (.metaVar b))
          || ctx.contains (Constraint.eqTerm (.metaVar b) (.metaVar a)) then
        ("", s!"restate the consumed facts that mention {pr.pat (.metaVar a)} with \
          {pr.pat (.metaVar b)}, which equals it")
      else ("", s!"case split on {pr.pat (.metaVar a)} = {pr.pat (.metaVar b)}")
  | .consumerCollide n _ _ =>
      ("", s!"two consumers of one linear fact down to Fr({pr.pat n}) coincide")
  | .splitAtoms l r =>
      ("", s!"split {pr.pat l} = {pr.pat r} on the ways to identify its nonces")
  | .conclusionEq F G s t =>
      ("", s!"#{s.val} and #{t.val} are one step: {pr.fact F} = {pr.fact G}")
  | .instantiate φ σ ρ =>
      let bs := σ.map (fun (m, p) => s!"?{m.val} ↦ {pr.pat p}")
        ++ ρ.map (fun (i, s) => s!"#{i.val} ↦ #{s.val}")
      ("", s!"instantiate {pr.formula φ} with {", ".intercalate bs}")
  | .openExistsMsg φ => ("", s!"open {pr.formula φ}")
  | .kuLog t s => ("", s!"KU({pr.pat t}) at #{s.val} was logged earlier")
  | .kuFact t j => ("", s!"KU({pr.pat t}) logged at #{j.val} is known after it")
  | .inLog t s => ("", s!"In({pr.pat t}) at #{s.val} was sent earlier")
  | .kuImplicit t j => ("", s!"split KU({pr.pat t}) at #{j.val} into its components' KU, earlier")
  | .kuUnique t i j => ("", s!"KU({pr.pat t}) logged at #{i.val} and #{j.val}: one step, #{i.val} = #{j.val}")
  | .kdUnique t i j => ("", s!"KD({pr.pat t}) concluded at #{i.val} and #{j.val}: one step, #{i.val} = #{j.val}")
  | .kdBeforeKu t i j => ("", s!"KD({pr.pat t}) known at #{i.val} comes before KU({pr.pat t}) at #{j.val}")
  | .producerAt F slot =>
      let head := headOfStr (toString F)
      (s!"chase {identOf head}{idxSuffix (occurrenceCandidates ctx head) (F, slot)}",
       s!"case-split the sources of {pr.fact F} at #{slot.val}")
  | .instanceEq s t =>
      if s == t then
        ("", s!"the step at #{s.val} has one instance: equate the premises, actions and \
          conclusions recorded there")
      else
        ("", s!"#{s.val} and #{t.val} are one step: equate their premises, actions and \
          conclusions")
  | .splitNotBefore i j =>
      ("", s!"case split on #{i.val} ≮ #{j.val}: #{i.val} = #{j.val}, or #{j.val} < #{i.val}")
  | .kdSource u s =>
      ("", s!"KD({pr.pat u}) at #{s.val} was extracted from a received output, through a chain \
        of deconstruction steps")
  | .kdChainStep t c u s =>
      ("", s!"the chain from KD({pr.pat t}) at #{c.val} to KD({pr.pat u}) before #{s.val} ends \
        at its start, or takes a deconstruction step")
  | .chainStep s k t l =>
      ("", s!"the chain (#{s.val}, {k}) ~~> (#{t.val}, {l}) ends there, or takes a \
        deconstruction step")
  | .nodeEq s t =>
      if s == t then
        ("", s!"the nodes at #{s.val} are one instance: equate their parameters")
      else
        ("", s!"#{s.val} and #{t.val} are one step: its nodes have one rule, and equal parameters")
  | .solvePremise t l =>
      match ((ctx.filterMap fun c => match c with
          | .node s n => if s == t then n.premise? l else none
          | _ => none).head?) with
      | some F =>
          let head := headOfStr (toString F)
          let at_ := if consumedSlot? F ctx.expand == some t then "" else s!" at #{t.val}"
          (s!"chase {identOf head}{idxSuffix (occurrenceCandidates ctx head) (F, t)}",
           s!"case-split the sources of {pr.fact F}{at_}")
      | none => ("", s!"case-split the sources of premise {l} of #{t.val}")
  | .edgeUnique (s, k, t, l) (s', k', t', l') =>
      ("", s!"the edges #{s.val}.{k} → #{t.val}.{l} and #{s'.val}.{k'} → #{t'.val}.{l'} are one \
        edge: one provider for a premise, one consumer for a linear conclusion")
  | .variants l r =>
      ("", s!"split {pr.pat l} = {pr.pat r} on the variants of {pr.pat l}")
  | .irreducibleEq l r p q =>
      ("", s!"decompose {pr.pat l} = {pr.pat r} as the irreducible {pr.pat p} = {pr.pat q}")
  | .substitute x t =>
      -- the metavariable as it is written: `pr` prints a pattern after the context's definitions,
      -- under which it would read as the term that replaces it
      ("", s!"substitute {pr.pat t} for {(Printer.plain : Printer Sig).pat (.metaVar x)}, which \
        the context defines so")
  | .solveFor l r x t =>
      let v := (Printer.plain : Printer Sig).pat (.metaVar x)
      ("", s!"solve {pr.pat l} = {pr.pat r} for {v}: {v} = {pr.pat t}")
  | .defVariants x t =>
      -- the metavariable as it is written, as for `substitute`
      let v := (Printer.plain : Printer Sig).pat (.metaVar x)
      ("", s!"split the definition {v} = {pr.pat t} on the variants of {pr.pat t}")
  | .sortVariants c =>
      let t := match c with | .isFresh t | .isConst t => t
      ("", s!"split {pr.cond c} on the variants of {pr.pat t}")
  | .normalize p q =>
      -- both as they are written: `pr` prints a pattern after the context's definitions
      let plain := (Printer.plain : Printer Sig)
      ("", s!"rewrite {plain.pat p} as {plain.pat q}, which is equal to it modulo the theory")

/-- Render one accepted move and its successor contexts as `(tactic text, description)`. -/
def renderStep (ctx : Ctx Sig) : Reduction Sig × List (Supply × Ctx Sig) → String × String
  | (r, cs) =>
      let (t, d) := stepText .plain ctx r
      (t, d ++ branchSuffix cs)

end Tamalean.Core.Refutation.Graph
