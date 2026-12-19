module

public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Engine.Search.FramePieces
public import Tamalean.Engine.Search.SliceSettle
public meta import Tamalean.Engine.Tactics.RefutationInteractive
public meta import Tamalean.Engine.Search.FramePieces
public meta import Tamalean.Engine.Search.SliceSettle

/-!
# The framed check: the kernel checks a plan with a frame

The framed check of `tamalean.check "kernel"` under `tamalean.settle "slice"`, the defaults
(`framedProofRef`, `RefutationInteractive.lean`): a file that imports this module has it.

`framedProof` rebuilds the plan as a literal term, as the standard check does, and asks compiled
code for the plan's pieces with their frames (`Search.framePiecesData`): for each piece its
supply, the context it starts from (the constraints of the context the plan reaches there that the
plan below reads), its frame, and the pieces cut out of it.  Each piece is an auxiliary theorem,
which the kernel checks when it is added: the supply bounds the start, and `checkFramedFrom`
accepts the sub-plan there with the frame, with the starts of the pieces cut out of it as its
leaves.  The kernel evaluates the kernel form of `checkFramedFrom` (`evalEqProof`; not with
`tamalean.kernelPrecompute false`), as the standard check does.  The goal is closed through
`checkFramedPiece_sound` and its forms (`FramedSound.lean`), which the file imports with the proof
library.

The pieces are of at most `tamalean.kernelPieceNodes` nodes, as the standard check's.  Where
compiled code gives no pieces the tactic checks the plan by `checkLeafPlan`: the pieces come with
the settling by the plan's read trace (`tamalean.settle "slice"`), and a plan settled otherwise
(`"auto"`, `"off"`, or the guard's fallback) has none.
-/

public meta section

namespace Tamalean.Engine.Refutation.Interactive

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Lean Lean.Meta Lean.Elab.Tactic

deriving instance ToExpr for Tamalean.Engine.Refutation.Checker.Frame

/-- The elements of a literal list. -/
private partial def listElems (e : Expr) : List Expr :=
  if e.isAppOfArity ``List.cons 3 then e.appFn!.appArg! :: listElems e.appArg! else []

/-- The sub-plan of a literal plan at a position. -/
private def subPlanE? (plan : Expr) (path : List Nat) : Option Expr :=
  path.foldlM (fun p i =>
    if p.isAppOfArity ``LeafPlan.reduce 3 then (listElems p.appArg!)[i]? else none) plan

/-- **A piece's auxiliary theorem, with a frame**: the supply `next` bounds the context `ctx`, and
`checkFramedFrom` accepts `plan` with `frame` from them, with the leaves `leaves`, both by
evaluation, which the kernel performs when the theorem is added, in a declaration of its own. -/
private def framedPieceTheorem (sig registry : Expr) (A : CheckerArgs)
    (next ctx frame plan leaves : Expr) : MetaM Expr := do
  let ctxTy := mkApp (mkConst ``Ctx) sig
  let dI ← destructorsE registry
  let bounds := mkApp3 (mkConst ``Supply.Bounds) sig next ctx
  let lhs := mkAppN (mkConst ``checkFramedFrom)
    #[sig, dI, registry, A.C, A.E, A.D, next, ctx, frame, plan]
  let rhs := mkApp2 (mkConst ``Option.some [Level.zero]) (mkApp (mkConst ``List [Level.zero]) ctxTy)
    leaves
  let checks ← mkEq lhs rhs
  let inst ← synthInstance (mkApp (mkConst ``Decidable) bounds)
  let hbounds := mkApp3 (mkConst ``of_decide_eq_true) bounds inst (← mkEqRefl (mkConst ``true))
  let hchecks ← evalEqProof ``checkFramedFrom
    #[sig, dI, registry, A.C, A.E, A.D, next, ctx, frame, plan] rhs
  let value := mkApp4 (mkConst ``And.intro) bounds checks hbounds hchecks
  Leaf.mkAuxTheoremOwnBudget (mkAnd bounds checks) value (kind? := `_framed_piece)

/-- What a piece's theorem states (`framedPieceTheorem`), with its decision procedure. -/
private def framedPieceProp (sig registry : Expr) (A : CheckerArgs)
    (next ctx frame plan leaves : Expr) : MetaM (Expr × Expr) := do
  let ctxTy := mkApp (mkConst ``Ctx) sig
  let dI ← destructorsE registry
  let bounds := mkApp3 (mkConst ``Supply.Bounds) sig next ctx
  let lhs := mkAppN (mkConst ``checkFramedFrom)
    #[sig, dI, registry, A.C, A.E, A.D, next, ctx, frame, plan]
  let rhs := mkApp2 (mkConst ``Option.some [Level.zero]) (mkApp (mkConst ``List [Level.zero]) ctxTy)
    leaves
  let checks ← mkEq lhs rhs
  let ib ← synthInstance (mkApp (mkConst ``Decidable) bounds)
  let ic ← synthInstance (mkApp (mkConst ``Decidable) checks)
  return (mkAnd bounds checks, mkApp4 (mkConst ``instDecidableAnd) bounds checks ib ic)

/-- The conjunction of `ps[lo:hi]` (`hi > lo`), balanced, with its decision procedure. -/
private partial def andTree (ps : Array (Expr × Expr)) (lo hi : Nat) : Expr × Expr :=
  if hi ≤ lo + 1 then ps[lo]! else
  let mid := (lo + hi) / 2
  let (p, ip) := andTree ps lo mid
  let (q, iq) := andTree ps mid hi
  (mkAnd p q, mkApp4 (mkConst ``instDecidableAnd) p q ip iq)

/-- From `h`, a proof of `andTree ps lo hi`, the proof of each of `ps[lo:hi]`, in order. -/
private partial def andProjs (ps : Array (Expr × Expr)) (lo hi : Nat) (h : Expr)
    (acc : Array Expr) : Array Expr :=
  if hi ≤ lo + 1 then acc.push h else
  let mid := (lo + hi) / 2
  let p := (andTree ps lo mid).1
  let q := (andTree ps mid hi).1
  let acc := andProjs ps lo mid (mkApp3 (mkConst ``And.left) p q h) acc
  andProjs ps mid hi (mkApp3 (mkConst ``And.right) p q h) acc

/-- How many pieces' statements one `native_decide` decides (`nativePieceProofs`): the compiler
nests the decision of a conjunction as deep as its conjuncts are many. -/
private def nativePiecesAtOnce : Nat := 8

/-- **The pieces' statements proved by compiled code** (`tamalean.check "native"`): for every
`nativePiecesAtOnce` of them, one `native_decide` of their conjunction, in an auxiliary theorem,
and each statement by projection from it.  With the proofs, the milliseconds of compiled code's
checks. -/
private def nativePieceProofs (ps : Array (Expr × Expr)) : MetaM (Array Expr × Nat) := do
  let t₀ ← IO.monoMsNow
  let mut proofs := #[]
  for lo in [0:ps.size:nativePiecesAtOnce] do
    let chunk := ps.extract lo (lo + nativePiecesAtOnce)
    let (conj, inst) := andTree chunk 0 chunk.size
    let h ← nativeTrue "the plan's pieces (`checkFramedFrom`)"
      (mkApp2 (mkConst ``Decidable.decide) conj inst)
    let hAll ← Leaf.mkAuxTheoremOwnBudget conj
      (mkApp3 (mkConst ``of_decide_eq_true) conj inst h) (kind? := `_framed_native)
    proofs := andProjs chunk 0 chunk.size hAll proofs
  return (proofs, (← IO.monoMsNow) - t₀)

/-- **The proof of a goal by a plan checked with a frame** (`FramedProof`); with `native`, the
pieces' checks made by compiled code (`nativePieceProofs`), the plans, the contexts and the frames
cut into definitions of bounded depth (`cutDeepAll`). -/
def framedProof : FramedProof :=
  fun sc sig registry dt ctx hv criteria? evs? A data handed? graph? graphOn? native => do
  -- the proof names the soundness of the framed checker: without it, the standard check
  unless (← getEnv).contains `Tamalean.Metatheory.Refutation.Checker.checkFramedPiece_sound do
    return none
  let dI ← destructorsE registry
  let planE ← leafPlanE sc data.plan
  let t₀ ← IO.monoMsNow
  -- the pieces the settling computed with this goal's plan, guarded (`Search.sliceSettled`,
  -- `Search.guardedSettling`), which the search's own evaluation returns with the plan; a plan
  -- the settling gave without them (the search's own settling, where the guard falls back or
  -- under another `tamalean.settle`) is checked by `checkLeafPlan`
  let some (pieces, stats, line, nodes) :=
      handed?.filter fun (_, _, _, nodes) => nodes == data.nodes
    | trace[tamalean.kernelPieces] "{sc.tacticName}: no frame for the plan of {data.nodes} \
        nodes (its settling gave no pieces); the kernel checks it without"
      return none
  let sliceLine := s!"; sliced by the read trace while settled, {nodes} nodes: {line}"
  let prepMs := (← IO.monoMsNow) - t₀
  let cTy := mkApp (mkConst ``Constraint) sig
  let ctxTy := mkApp (mkConst ``Ctx) sig
  -- the start of each piece, as a literal; the root's is the goal's context
  let t₁ ← IO.monoMsNow
  let mut starts : Std.HashMap (List Nat) Expr := {}
  for (path, _, start, _, _, _, _) in pieces do
    let lit ← if path.isEmpty then pure ctx else
      liftMetaM do return listE cTy (← start.mapM (constraintE sc registry))
    starts := starts.insert path lit
  let litMs := (← IO.monoMsNow) - t₁
  -- a piece whose start a piece already proved has too takes that one's proof, which names the
  -- start alone, not the supply (`checkFramedPiece_sound`): symmetric branches, with other
  -- supplies, are checked once, and the pieces below the piece that takes it not at all.  The
  -- pieces are walked depth first from the root, each proved after the pieces cut out of it, and
  -- a piece takes only the proof of a piece already proved: never one above it, nor one that
  -- takes its own, so that every proof is built before it is used.
  let byPath : Std.HashMap (List Nat) _ :=
    pieces.foldl (fun m pc => m.insert pc.1 pc) ({} : Std.HashMap (List Nat) _)
  let mut alias : Std.HashMap (List Nat) (List Nat) := {}
  let mut provedBy : Std.HashMap Expr (List Nat) := {}
  let mut order : Array (List Nat) := #[]
  let mut seen : Std.HashSet (List Nat) := {}
  let mut stack : List (List Nat × Bool) := [([], false)]
  while true do
    match stack with
    | [] => break
    | (path, done) :: rest =>
        stack := rest
        let start? := starts[path]?
        if done then
          order := order.push path
          if let some start := start? then
            unless provedBy.contains start do provedBy := provedBy.insert start path
        else if !seen.contains path then
          seen := seen.insert path
          match start?.bind (provedBy[·]?) with
          | some q =>
              alias := alias.insert path q
              order := order.push path
          | none =>
              let subs := match byPath[path]? with
                | some (_, _, _, _, subs, _, _) => subs
                | none => []
              stack := subs.foldl (fun st d => if seen.contains d then st else (d, false) :: st)
                ((path, true) :: stack)
  -- under "native": every piece's statement, its terms cut with one cache, decided by compiled
  -- code (`nativePieceProofs`)
  let mut checkMs := 0
  let mut nativeThm : Std.HashMap (List Nat) Expr := {}
  if native then
    let t₀ ← IO.monoMsNow
    let mut terms : Array Expr := #[]
    let mut ps : Array (List Nat) := #[]
    for path in order do
      if alias.contains path then continue
      let some (_, _, _, frame, subs, _, _) := byPath[path]?
        | throwError "{sc.tacticName}: no piece at a position the plan's pieces name"
      let some sub := subPlanE? planE path
        | throwError "{sc.tacticName}: no sub-plan at the position of a piece"
      terms := terms ++ #[sub, starts[path]!, listE ctxTy (subs.map (starts[·]!)), toExpr frame]
      ps := ps.push path
    let (cut, n) ← cutDeepAll terms
    let mut props : Array (Expr × Expr) := #[]
    for path in ps, i in [0:ps.size] do
      let some (_, (a, b), _, _, _, _, _) := byPath[path]?
        | throwError "{sc.tacticName}: no piece at a position the plan's pieces name"
      let next := mkApp2 (mkConst ``Supply.mk) (mkNatLit a) (mkNatLit b)
      -- the plan, the start, the leaves and the frame, each cut
      props := props.push (← framedPieceProp sig registry A next cut[4 * i + 1]! cut[4 * i + 3]!
        cut[4 * i]! cut[4 * i + 2]!)
    let (proofs, ms) ← nativePieceProofs props
    for path in ps, pf in proofs do
      nativeThm := nativeThm.insert path pf
    checkMs := (← IO.monoMsNow) - t₀
    trace[tamalean.kernelPieces] "{sc.tacticName}: compiled code checks the {ps.size} pieces of \
      the plan of {data.nodes} nodes, its terms in {n} definitions, in {ms} ms"
  -- each piece in that order: its theorem, and the proof that no valuation realizes its start
  let mut pieceMs : Array Nat := #[]
  let mut closed : Std.HashMap (List Nat) Expr := {}
  for path in order do
    if let some q := alias[path]? then
      closed := closed.insert path closed[q]!
      continue
    let some (_, (a, b), _, frame, subs, _, _) := byPath[path]?
      | throwError "{sc.tacticName}: no piece at a position the plan's pieces name"
    let start := starts[path]!
    let some sub := subPlanE? planE path
      | throwError "{sc.tacticName}: no sub-plan at the position of a piece"
    let next := mkApp2 (mkConst ``Supply.mk) (mkNatLit a) (mkNatLit b)
    let leaves := subs.toArray.map (starts[·]!)
    let leavesE := listE ctxTy leaves.toList
    let frameE := toExpr frame
    let t ← IO.monoMsNow
    let thm ← match nativeThm[path]? with
      | some pf => pure pf
      | none => framedPieceTheorem sig registry A next start frameE sub leavesE
    checkMs := checkMs + ((← IO.monoMsNow) - t)
    pieceMs := pieceMs.push ((← IO.monoMsNow) - t)
    let hleaves ← mkMemForall registry dt sig leaves (subs.toArray.map (closed[·]!))
    let piece := #[frameE, sub, next, start, leavesE, thm, hleaves]
    closed := closed.insert path <| match graph?, criteria?, evs? with
      | some (S, hS), some (R, hn), some evs =>
          match graphOn? with
          | some (NR, hnr) =>
            mkAppN (mkConst `Tamalean.Metatheory.Refutation.Checker.checkFramedPiece_sound_graphOn)
              (#[sig, dI, registry, A.C, A.E, R, A.ev, evs, S, NR, hS, dt, hv, .fvar hn, hnr] ++
                piece)
          | none =>
          mkAppN (mkConst `Tamalean.Metatheory.Refutation.Checker.checkFramedPiece_sound_graph)
            (#[sig, dI, registry, A.C, A.E, R, A.ev, evs, S, hS, dt, hv, .fvar hn] ++ piece)
      | some (S, hS), _, _ =>
          mkAppN (mkConst `Tamalean.Metatheory.Refutation.Checker.checkFramedPiece_sound_all_graph)
            (#[sig, dI, registry, A.C, A.E, S, hS, dt, hv] ++ piece)
      | none, some (R, hn), some evs =>
          mkAppN (mkConst `Tamalean.Metatheory.Refutation.Checker.checkFramedPiece_sound)
            (#[sig, dI, registry, A.C, A.E, R, A.ev, evs, dt, hv, .fvar hn] ++ piece)
      | none, _, _ =>
          mkAppN (mkConst `Tamalean.Metatheory.Refutation.Checker.checkFramedPiece_sound_all)
            (#[sig, dI, registry, A.C, A.E, dt, hv] ++ piece)
  if pieces.length > 1 && tamalean.certifyStats.get (← getOptions) then
    let root := (pieces.find? fun (path, _) => path.isEmpty).map (·.2.2.2.2.2.1) |>.getD 0
    let others := pieces.filterMap fun (path, _, _, _, _, nodes, _) =>
      if path.isEmpty then none else some nodes
    logInfo s!"{sc.tacticName}: the kernel checks the plan of {data.nodes} nodes in \
      {pieces.length} pieces of {piecesLine root others} nodes"
  let reused := alias.size
  let unchecked := pieces.length - order.size
  if tamalean.timePhases.get (← getOptions) then
    -- by kind of reduction: nodes, runs to find the reads, the guesses that gave them
    let kinds := (stats.map (·.kind)).toList.eraseDups
    let byKind := kinds.map fun k =>
      let ss := stats.filter (·.kind == k)
      s!"{k} {ss.size}/{ss.foldl (· + ·.tests) 0}/{ss.foldl (· + ·.reads) 0}\
        {(List.range 4).map fun l => (ss.filter (·.level == l)).size}"
    logInfo s!"{sc.tacticName}: framed reads by kind (nodes/runs/reads[by none, reader, names, \
      whole]): {", ".intercalate byKind}"
    let sizes := pieces.map fun (_, _, start, _, _, nodes, _) => (nodes, start.length)
    logInfo s!"{sc.tacticName}: framed: {pieces.length} pieces (nodes, constraints at the start: \
      {sizes}), frames {prepMs} ms, starts as terms {litMs} ms, kernel {checkMs} ms \
      (by piece checked: {pieceMs}; {reused} pieces take the proof of another with their start, \
      {unchecked} below them not checked); \
      {stats.size} reductions read {stats.foldl (· + ·.reads) 0} constraints, found in \
      {stats.foldl (· + ·.tests) 0} runs; they put {stats.foldl (· + ·.front) 0} constraints \
      in front, of which the plan below reads {stats.foldl (· + ·.frontRead) 0}; \
      {(stats.filter fun s => s.cases == 1 && s.frontRead == 0).size} of the \
      {(stats.filter (·.cases == 1)).size} reductions with one case add nothing that is read\
      {sliceLine}"
  let some proof := closed[([] : List Nat)]?
    | throwError "{sc.tacticName}: the plan's pieces have no root"
  return some (proof, checkMs)

initialize framedProofRef.set (some framedProof)

end Tamalean.Engine.Refutation.Interactive
