module

public import Tamalean.Engine.Search.Framing

/-!
# The frame of a plan, in pieces, each started from the constraints it reads

`frameOf` (`Framing.lean`) walks a plan once and writes its frame as it goes.  Here the walk is in
two passes, so that a piece of the plan can start from a **slice** of its context:

* `chooseFrom` walks the plan on the real contexts alone and records, at each reduction, the
  constraints it reads, where each constraint of each case comes from (the context, or what the
  framed case puts in front), and, bottom up, the constraints of the context that the plan below
  **needs**: those a reduction or a closer below reads, traced back through the cases.  The
  plan below a reduction is walked first: a reduction that rewrites the context (`substitute`)
  then reads only what it must to write the constraints needed below, and the constraints it
  would have rewritten for nobody stay as they are, unread.  It also decides where the plan is
  cut into pieces of at most `bound` nodes (as the tactic's `pieceCuts`).
* `layoutFrom` then writes the frames, from positions alone.  At the root and at each cut the
  context is trimmed to the constraints needed below (`Frame.trim`), so a piece's start, which
  the kernel compares with a literal, holds only those.

`framePieces` gives the pieces: for each, its supply, its start, its frame, and the pieces cut
out of it in the plan's order, whose starts are the leaves `checkFramedFrom` returns.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

mutual
/-- **What the frame's walk chooses at each node of a plan**, read on the real contexts. -/
inductive Choice (Sig : GProtocolSignature) where
  | lean
  | close (idxs : Array Nat)
  /-- `run`: the reduction the walk ran, its supply, and the reduction run on a part of the
  context (`Staged.run`, its context-free work done once), for the runs of the steps again on
  respelled constraints (`respellBelow`). -/
  | reduce (idxs : Array Nat) (whole : Bool) (cases : List (ChoiceCase Sig))
      (run : Reduction Sig × Supply × (Ctx Sig → Option (List (Supply × Ctx Sig))))
  /-- The supply raised (`Frame.bump`), and the choices of the plan below, on the same context. -/
  | bump (next : Supply) (sub : Choice Sig)
/-- A case of a reduction: its supply and real context; how many constraints the framed case
puts in front; for each constraint of the real context, the context's constraint it is
(`(true, p)`) or the one in front (`(false, j)`); the constraints the plan below needs; whether
the case is cut out as a piece of its own, and the nodes of its sub-plan above its own cuts. -/
inductive ChoiceCase (Sig : GProtocolSignature) where
  | mk (next : Supply) (ctx : Ctx Sig) (front : Nat) (src : Array (Bool × Nat))
      (needed : Array Nat) (cut : Bool) (nodes : Nat) (sub : Choice Sig)
end

mutual
/-- **The choices of a plan** checked from `next` and `ctx`, with the constraints of `ctx` it
needs, its nodes above its cuts, and the statistics of its nodes; `none` where the plain checker
rejects the plan. -/
partial def chooseFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (bound : Nat)
    (next : Supply) (ctx : Ctx Sig) (stats : Array FrameStat) :
    LeafPlan Sig → Option (Choice Sig × Array Nat × Nat × Array FrameStat)
  | .leaf .lean => some (.lean, Array.range ctx.length, 1, stats)
  | .leaf (.closer _ keep) =>
      let idxs := (keep.filter (· < ctx.length)).toArray
      some (.close idxs, sortDedup idxs, 1, stats)
  | .reduce r ps => do
      -- the reduction, run here and on the parts of `ctx` tried for its reads
      let st := Staged.of registry D next ctx r
      let run := fun S => st.run registry D next S
      let cases ← run ctx
      let arr := ctx.toArray
      let n := arr.size
      let infos := cases.map (caseInfo ctx)
      let additive := infos.all (·.additive)
      -- the plan below first, on the real cases: what it needs of each
      let (below, stats) ← chooseList registry D bound infos ps stats
      -- what the reduction reads: what it must, to give what the plan below needs
      let (idxs, cs, tests, level) := readsFor registry D next ctx r cases infos additive
        (below.map (·.2.1)) run
      let subs := (below.zip cs).map fun ((info, needed, nodes, sub), c) =>
        let front := if additive then info.new else c.2
        -- a constraint the framed case does not have (`front.idxOf` past the end) is one the
        -- plan below does not need
        let src := ((info.ctx.zip info.aligned.toList).zipIdx.map fun ((x, a), k) =>
          match a with
          | some p => (true, p)
          | none => (false, if additive then k else front.idxOf x)).toArray
        (info, front.length, src, needed, nodes, sub)
      let stats := stats.push
        { kind := reductionTag r, ctx := n, reads := idxs.size, whole := !additive, tests, level
          exact := idxs.size == n
          cases := subs.length
          front := subs.foldl (fun n (_, front, _, _, _, _) => n + front) 0
          frontRead := subs.foldl (fun n (_, front, src, needed, _, _) =>
            n + (sortDedup (needed.filterMap fun k => match src[k]! with
              | (false, j) => if j < front then some j else none
              | _ => none)).size) 0 }
      -- the cuts: the largest cases first, until the rest fits
      let sizes := subs.toArray.map fun (_, _, _, _, nodes, _) => nodes
      let order := ((List.range sizes.size).filter fun i => sizes[i]! > 1).mergeSort
        fun i j => sizes[i]! ≥ sizes[j]!
      let (size, cut) := order.foldl (fun (size, cut) i =>
          if bound == 0 || size ≤ bound then (size, cut)
          else (size - sizes[i]! + 1, cut.push i)) (1 + sizes.foldl (· + ·) 0, (#[] : Array Nat))
      let cases := subs.zipIdx.map fun ((info, front, src, needed, nodes, sub), i) =>
        ChoiceCase.mk info.supply info.ctx front src needed (cut.contains i) nodes sub
      let reads := subs.foldl (fun acc (_, _, src, needed, _, _) =>
        acc ++ needed.filterMap fun k => match src[k]! with
          | (true, p) => some p
          | _ => none) idxs
      some (.reduce idxs (!additive) cases (r, next, run), sortDedup reads, size, stats)
/-- Companion of `chooseFrom`: the real cases of a reduction with their sub-plans; for each, the
constraints its sub-plan needs, the nodes above its cuts, and its choices. -/
partial def chooseList (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (bound : Nat) :
    List (CaseInfo Sig) → List (LeafPlan Sig) → Array FrameStat →
      Option (List (CaseInfo Sig × Array Nat × Nat × Choice Sig) × Array FrameStat)
  | [], [], stats => some ([], stats)
  | info :: cs, p :: ps, stats => do
      let (sub, needed, nodes, stats) ← chooseFrom registry D bound info.supply info.ctx stats p
      let (subs, stats) ← chooseList registry D bound cs ps stats
      some ((info, needed, nodes, sub) :: subs, stats)
  | _, _, _ => none
end

/-- **A piece of a plan with its frame**: the position of its sub-plan, its supply, the context
it starts from, its frame, the positions of the pieces cut out of it, in the plan's order (their
starts are the leaves `checkFramedFrom` returns), its nodes, and the real context at its
position. -/
structure FramePiece (Sig : GProtocolSignature) where
  path : List Nat
  next : Supply
  start : Ctx Sig
  frame : Frame
  subs : List (List Nat)
  nodes : Nat
  real : Ctx Sig

/-- A level no constraint has: that of a constraint a slice left out. -/
def noLevel : Nat := 1000000000000

/-- **A slice**: the constraints `needed` of a context of `fsize` constraints in which the real
constraint `k` is at the level `pos[k]`.  The gaps of their positions, the constraints in that
order (off the real context `ctx`), and their levels in the slice. -/
def sliceOf (ctx : Ctx Sig) (fsize : Nat) (pos : Array Nat) (needed : Array Nat) :
    Option (List Nat × Ctx Sig × Array Nat) := do
  let arr := ctx.toArray
  unless needed.all fun k => pos[k]! < fsize do none
  let byPos := (needed.map fun k => (fsize - 1 - pos[k]!, k)).qsort fun a b => a.1 < b.1
  -- each position once, with the real constraints at it
  let (ps, ks, ranks) := byPos.foldl (fun (ps, ks, ranks) (p, k) =>
      if ps.back? == some p then (ps, ks, ranks.push (k, ps.size - 1))
      else (ps.push p, ks.push k, ranks.push (k, ps.size)))
    ((#[] : Array Nat), (#[] : Array Nat), (#[] : Array (Nat × Nat)))
  let m := ps.size
  let pos' := ranks.foldl (fun acc (k, rank) => acc.set! k (m - 1 - rank))
    (Array.replicate arr.size noLevel)
  some (gapsOf ps.toList, ks.toList.map fun k => arr[k]!, pos')

/-- **The frames of a plan's pieces**, from its choices: the frame of the plan at `path` above its
cuts, in a context of `fsize` constraints in which the real constraint `k` is at the level
`pos[k]`, with the pieces cut out of it, in order; the pieces below are added to the state. -/
partial def layoutFrom (path : List Nat) (fsize : Nat) (pos : Array Nat) :
    Choice Sig → StateT (Array (FramePiece Sig)) Option (Frame × List (List Nat))
  | .lean => pure (.lean, [])
  | .bump next sub => do
      let (f, below) ← layoutFrom path fsize pos sub
      pure (.bump next.term next.slot f, below)
  | .close idxs => do
      unless idxs.all fun i => pos[i]! < fsize do failure
      let (gaps, perm) := readsAt (idxs.map fun i => fsize - 1 - pos[i]!)
      pure (.close gaps perm, [])
  | .reduce idxs whole cases _ => do
      unless idxs.all fun i => pos[i]! < fsize do failure
      let (gaps, perm) := readsAt (idxs.map fun i => fsize - 1 - pos[i]!)
      let mut fs := #[]
      let mut subs := []
      for c in cases, i in [0:cases.length] do
        let .mk next ctx front src needed cut nodes sub := c
        let fsize' := fsize + front
        let pos' := src.map fun (old, j) =>
          if old then pos[j]! else if j < front then fsize' - 1 - j else noLevel
        let q := path ++ [i]
        if cut then
          let (gaps, start, pos'') ← (sliceOf ctx fsize' pos' needed : Option _)
          let (f, below) ← layoutFrom q start.length pos'' sub
          modify (·.push { path := q, next, start, frame := f, subs := below, nodes, real := ctx })
          fs := fs.push (.trim gaps .lean)
          subs := subs ++ [q]
        else
          let (f, below) ← layoutFrom q fsize' pos' sub
          fs := fs.push f
          subs := subs ++ below
      pure (.reduce gaps perm whole fs.toList, subs)
where
  /-- How a frame names positions, in their order (`Ctx.reads`). -/
  readsAt (own : Array Nat) : List Nat × List Nat :=
    let sorted := sortDedup own
    (gapsOf sorted.toList, if sorted == own then [] else own.toList.map fun p => sorted.idxOf p)

/-- **The pieces of a plan with their frames**: the plan checked from the supply `next` and the
context `ctx`, cut into pieces of at most `bound` nodes (`0`: not cut), the root's first, which
starts from `ctx` and trims it to what the plan needs; with the nodes' statistics.  `none` where
the plain checker rejects the plan. -/
def framePieces (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (bound : Nat) (next : Supply)
    (ctx : Ctx Sig) (plan : LeafPlan Sig) :
    Option (List (FramePiece Sig) × Array FrameStat) := do
  let (choice, needed, nodes, stats) ← chooseFrom registry D bound next ctx #[] plan
  let (gaps, start, pos) ← sliceOf ctx ctx.length
    ((Array.range ctx.length).map fun i => ctx.length - 1 - i) needed
  let ((f, subs), pieces) ← (layoutFrom [] start.length pos choice).run #[]
  some ({ path := [], next, start := ctx, frame := .trim gaps f, subs, nodes, real := ctx } ::
    pieces.toList, stats)

/-- A piece as the elaborator reads it: the position, the supply's two numbers, the start
encoded, the frame, the pieces cut out of it, the nodes, and the real context encoded where
asked (for comparisons with the plain checker). -/
abbrev FramePieceD :=
  List Nat × (Nat × Nat) × List Checker.ConstraintD × Frame × List (List Nat) × Nat ×
    List Checker.ConstraintD

/-- `framePieces`, checked by compiled code (`checkFramedFrom` on each piece gives the starts of
the pieces cut out of it) and encoded.  `none` where there are no pieces, a check fails, or a
context does not encode.  The tactic compiles a term that applies it, once per goal: not
specialized to the model there (`sliceSettled`). -/
@[nospecialize, noinline]
def framePiecesData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (bound : Nat) (withReal : Bool)
    (ctx : Ctx Sig) (plan : LeafPlan Sig) :
    Option (List FramePieceD × Array FrameStat) := do
  let (pieces, stats) ← framePieces registry D bound (Supply.ofCtx ctx) ctx plan
  let subPlan := fun (path : List Nat) => path.foldlM (fun (p : LeafPlan Sig) i =>
    match p with
    | .reduce _ cases => cases[i]?
    | .leaf _ => none) plan
  let out ← pieces.mapM fun p => do
    let sub ← subPlan p.path
    let leaves ← checkFramedFrom registry D p.next p.start p.frame sub
    let starts ← p.subs.mapM fun q => (pieces.find? (·.path == q)).map (·.start)
    unless leaves == starts do none
    let start ← Checker.encodeCtx registry p.start
    let real ← if withReal then Checker.encodeCtx registry p.real else some []
    some (p.path, (p.next.term, p.next.slot), start, p.frame, p.subs, p.nodes, real)
  some (out, stats)

end Tamalean.Engine.Refutation.Search
